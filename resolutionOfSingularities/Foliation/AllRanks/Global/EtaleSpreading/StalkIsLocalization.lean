import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

abbrev algebraLocAt (B : Subalgebra k E) (Q : Ideal B) [hQ : Q.IsPrime] : Algebra B (localizationAt B Q) :=
  (Subalgebra.inclusion (Local.Slicing.le_localizationAt B Q hQ)).toRingHom.toAlgebra

theorem algebraLocAt_coe (B : Subalgebra k E) (Q : Ideal B) [Q.IsPrime] (b : B) :
    letI := algebraLocAt B Q
    ((algebraMap B (localizationAt B Q) b : localizationAt B Q) : E) = (b : E) := rfl

theorem isScalarTower_localizationAt (B : Subalgebra k E) (Q : Ideal B) [Q.IsPrime] :
    letI := algebraLocAt B Q
    IsScalarTower k B (localizationAt B Q) := by
  letI := algebraLocAt B Q
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

noncomputable def localizationEquivLocAt (B : Subalgebra k E) (Q : Ideal B) [hQ : Q.IsPrime] :
    Localization.AtPrime Q ≃ₐ[k] localizationAt B Q := by
  letI := algebraLocAt B Q
  haveI := isScalarTower_localizationAt B Q
  haveI := Local.Slicing.isLocalization_localizationAt B Q hQ
  exact (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (localizationAt B Q)).restrictScalars k

theorem localizationEquivLocAt_algebraMap (B : Subalgebra k E) (Q : Ideal B) [Q.IsPrime] (b : B) :
    ((localizationEquivLocAt B Q (algebraMap B (Localization.AtPrime Q) b) : localizationAt B Q) : E) = (b : E) := by
  letI := algebraLocAt B Q
  haveI := isScalarTower_localizationAt B Q
  haveI := Local.Slicing.isLocalization_localizationAt B Q inferInstance
  unfold localizationEquivLocAt
  rw [AlgEquiv.restrictScalars_apply, AlgEquiv.commutes]
  rfl

theorem localizationEquivLocAt_symm_coe (B : Subalgebra k E) (Q : Ideal B) [Q.IsPrime] (b : B) :
    (localizationEquivLocAt B Q).symm ⟨(b : E), Local.Slicing.le_localizationAt B Q inferInstance b.2⟩ =
      algebraMap B (Localization.AtPrime Q) b := by
  rw [AlgEquiv.symm_apply_eq]
  exact Subtype.ext (localizationEquivLocAt_algebraMap B Q b).symm

end Foliation.AllRanks.Global.EtaleSpreading
