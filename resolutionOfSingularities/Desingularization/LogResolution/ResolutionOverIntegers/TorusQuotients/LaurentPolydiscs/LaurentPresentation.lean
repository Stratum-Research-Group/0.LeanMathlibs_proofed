import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.DistinguishedPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartPolynomialEvaluation
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

noncomputable def toAlgHomOfIsLocalizationInt {k A L : Type u} [CommRing k] [CommRing A] [CommRing L] [Algebra k A] [Algebra k L]
    (hloc : ∃ M : Submonoid ℤ, IsLocalization M k) (f : A →+* L) : A →ₐ[k] L :=
  { f with
    commutes' := fun r => by
      obtain ⟨M, hM⟩ := hloc
      have h : f.comp (algebraMap k A) = algebraMap k L :=
        IsLocalization.ringHom_ext M (RingHom.ext_int _ _)
      exact RingHom.congr_fun h r }

theorem toAlgHomOfIsLocalizationInt_apply {k A L : Type u} [CommRing k] [CommRing A] [CommRing L] [Algebra k A] [Algebra k L]
    (hloc : ∃ M : Submonoid ℤ, IsLocalization M k) (f : A →+* L) (x : A) : toAlgHomOfIsLocalizationInt hloc f x = f x := rfl

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

variable (K) in
structure LaurentPresentation (P : UntiltPoint V k K') (l : ℕ) where
  A : Subalgebra k K'
  v : Fin l → K'
  hv : ∀ i, v i ≠ 0
  subalgebra_le_support : A ≤ P.R
  hvR : ∀ i, v i ∈ P.R
  hviR : ∀ i, (v i)⁻¹ ∈ P.R
  pre : A →+* LaurentRing (comapBase (K := K) P.R) l
  hpre : ∀ a, laurentEval (comapBase (K := K) P.R) v hv (pre a) = a
  hterm : ∀ a d, laurentEval (comapBase (K := K) P.R) v hv (AddMonoidAlgebra.single d ((pre a).coeff d)) ∈ A

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
