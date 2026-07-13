import Prim.Elliptical.Models.SignedExchangeableCoordinates.LawConstructors.UnorderedIndependentStandardized

/-!
Stable citation surface for actual laws with jointly signed-exchangeable
principal coordinates. This model need not be elliptical and does not assume
coordinate independence.
-/

namespace Prim.Release.StochasticRepresentation

noncomputable section

/-- Jointly signed-exchangeable standardized-coordinate model. -/
abbrev SignedExchangeableCoordinateModel (d : Nat) :=
  Prim.Elliptical.SignedExchangeableCoordinates.Model d

/-- Law-level model requiring only signed-permutation invariance in distribution. -/
abbrev SignedExchangeableCoordinateLawModel
    {d : Nat} {Omega : Type*} [MeasurableSpace Omega]
    (mu : MeasureTheory.Measure Omega) (Z : Omega -> Prim.Vec d) :=
  Prim.Elliptical.SignedExchangeableCoordinates.LawModel mu Z

/-- Construct the law model from i.i.d. symmetric coordinate random variables. -/
abbrev signedExchangeableLawModelOfIIDSymmetricConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.LawModel.ofIIDSymmetric

/--
Construct the canonical law model after coordinatewise variance
standardization. Coordinate `0` is the internal reference and raw second
moments are sorted internally.
-/
abbrev signedExchangeableLawModelOfIndependentStandardizedConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.LawModel.ofIndependentStandardized

/-- Actual-law representation in an orthogonal covariance-PCA basis. -/
abbrev SignedExchangeableCoordinateRepresentation
    {d : Nat} {Omega : Type*} [MeasurableSpace Omega]
    (mu : MeasureTheory.Measure Omega) (X : Omega -> Prim.Vec d) :=
  Prim.Elliptical.SignedExchangeableCoordinates.Representation mu X

/-- Construct the theorem representation from law-level signed exchangeability. -/
abbrev signedExchangeableRepresentationOfLawModelConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.Representation.ofLawModel

/--
Direct i.i.d. symmetric-coordinate citation: the primitive coordinate law and
explicit ambient formula imply the bundled PCA-coordinate certificate.
-/
abbrev iidSymmetricCoordinateActualPcaSelectionOptimalityConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.Representation.iidSymmetricActualPcaSelectionOptimality

/--
Primary independent-coordinate citation: variance-standardized common-shape
coordinates and `X =d location + Q W` imply the bundled PCA certificate;
the input coordinates may occur in any order and no reference index is supplied.
-/
abbrev independentStandardizedCoordinateActualPcaSelectionOptimalityConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.Representation.independentStandardizedActualPcaSelectionOptimality

/--
Primary law-level citation: jointly packages trace, equal-probability
minimum-volume, and Frobenius optimality after covariance PCA.
-/
abbrev signedExchangeableLawLevelActualPcaSelectionOptimalityConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.Representation.lawLevelActualPcaSelectionOptimality

/-- Covariance-PCA basis derived from the actual-law representation. -/
abbrev signedExchangeableCovariancePrincipalBasisConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.Representation.toCovariancePrincipalBasisData

/-- Actual preserved trace on a canonical central box after covariance PCA. -/
abbrev signedExchangeableActualPcaTraceConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.Representation.actualPcaTrace

/-- Probability content of a canonical actual covariance-PCA box. -/
abbrev signedExchangeableActualPcaBoxProbabilityConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.Representation.actualPcaBoxProbability

/-- Geometric volume of a canonical actual covariance-PCA box. -/
abbrev signedExchangeableActualPcaBoxVolumeConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.Representation.actualPcaBoxVolume

/-- Preserved covariance Frobenius norm on a canonical actual covariance-PCA box. -/
abbrev signedExchangeableActualPcaFrobeniusNormConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.Representation.actualPcaFrobeniusNorm

/--
Fixed-cardinality actual-law trace optimality: leading PCA coordinates minimize,
and pettiest PCA coordinates maximize.
-/
abbrev signedExchangeableActualPcaTraceSelectionOptimalityConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.Representation.actualPcaTraceSelectionOptimality

/-- Equal-probability, coverage, and minimum-volume theorem without ellipticity. -/
abbrev signedExchangeableActualPcaEqualProbabilityMinimumVolumeCoverageConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.Representation.actualPcaEqualProbabilityMinimumVolumeWithCoverage

/-- Fixed-cardinality actual-law Frobenius-norm optimality without ellipticity. -/
abbrev signedExchangeableActualPcaFrobeniusNormSelectionOptimalityConst :=
  @Prim.Elliptical.SignedExchangeableCoordinates.Representation.actualPcaFrobeniusNormSelectionOptimality

end

end Prim.Release.StochasticRepresentation
