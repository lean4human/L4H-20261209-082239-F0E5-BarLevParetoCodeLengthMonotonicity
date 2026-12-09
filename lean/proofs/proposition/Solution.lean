-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Resource.MinimumRetrievalTime

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  refine D5.S3.Resource.MinimumRetrievalTime.result ?_
  intro model
  exact @h model.carrier model.field model.finite
