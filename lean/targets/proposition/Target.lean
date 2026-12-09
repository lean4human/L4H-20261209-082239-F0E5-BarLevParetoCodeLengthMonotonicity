import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal


/-- One draw assigns equal mass to each physical column index. -/
noncomputable def BarLevPareto.uniformPmf (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- Independent uniform draws with replacement. -/
noncomputable def BarLevPareto.uniformSamples (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ => (BarLevPareto.uniformPmf α).toMeasure)

open Classical in
/-- The first recovery time, with value infinity if recovery never occurs. -/
noncomputable def BarLevPareto.minimumTime {Ω : Type*} (recovered : ℕ → Ω → Prop) (sample : Ω) : ℝ≥0∞ :=
  if found : ∃ time, recovered time sample then (Nat.find found : ℝ≥0∞) else ⊤

/-- Recovery occurs when the drawn columns span a subspace containing the whole file. -/
noncomputable def BarLevPareto.retrievalTime {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (columns : α → V) (file : Submodule K V) (sample : ℕ → α) : ℝ≥0∞ :=
  BarLevPareto.minimumTime
    (fun time draws => file ≤ Submodule.span K (Set.range (fun j : Fin time => columns (draws j))))
    sample

/-- For a full-rank code this real integral is the finite mean retrieval time. -/
noncomputable def BarLevPareto.meanRetrievalTime {K : Type*} [Field K] {k n : ℕ} [NeZero n]
    (columns : Fin n → (Fin k → K)) (file : Submodule K (Fin k → K)) : ℝ :=
  ∫ sample, (BarLevPareto.retrievalTime columns file sample).toReal
    ∂BarLevPareto.uniformSamples (Fin n)

noncomputable def BarLevPareto.firstFile (K : Type*) [Field K] (s₁ s₂ : ℕ) :
    Submodule K (Fin (s₁ + s₂) → K) :=
  Submodule.span K ((Pi.basisFun K (Fin (s₁ + s₂))) '' {i | i.val < s₁})

noncomputable def BarLevPareto.secondFile (K : Type*) [Field K] (s₁ s₂ : ℕ) :
    Submodule K (Fin (s₁ + s₂) → K) :=
  Submodule.span K ((Pi.basisFun K (Fin (s₁ + s₂))) '' {i | s₁ ≤ i.val})

/-- The length increase preserves both retrieval-time upper bounds over the same field. -/
noncomputable def BarLevPareto.codeLengthMonotonicity (K : Type*) [Field K] : Prop :=
  ∀ (s₁ s₂ : ℕ) (hs₁ : 0 < s₁), 0 < s₂ → 2 ≤ max s₁ s₂ →
    ∀ (n : ℕ) (hn : s₁ + s₂ ≤ n),
      letI : NeZero n := ⟨by omega⟩
      ∀ columns : Fin n → (Fin (s₁ + s₂) → K),
        Matrix.rank (Matrix.of (fun row col => columns col row)) = s₁ + s₂ →
        ∃ successor : Fin (n + 1) → (Fin (s₁ + s₂) → K),
          Matrix.rank (Matrix.of (fun row col => successor col row)) = s₁ + s₂ ∧
          BarLevPareto.meanRetrievalTime successor (BarLevPareto.firstFile K s₁ s₂) ≤
            BarLevPareto.meanRetrievalTime columns (BarLevPareto.firstFile K s₁ s₂) ∧
          BarLevPareto.meanRetrievalTime successor (BarLevPareto.secondFile K s₁ s₂) ≤
            BarLevPareto.meanRetrievalTime columns (BarLevPareto.secondFile K s₁ s₂)

/-- Bar-Lev, arXiv:2603.17154v2, §VII-A, Conjecture 2. -/
noncomputable def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], BarLevPareto.codeLengthMonotonicity K

