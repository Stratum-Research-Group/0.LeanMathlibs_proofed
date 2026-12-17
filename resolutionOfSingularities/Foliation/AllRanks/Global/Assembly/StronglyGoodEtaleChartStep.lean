import Foliation.AllRanks.Global.Assembly.StronglyGoodEtaleChartStepAbstract
import Foliation.AllRanks.Global.Assembly.DominationAndCompleteness
import Foliation.Curves.GaloisCharts.GoodDerivationFlatEtale
import Foliation.Curves.GaloisCharts.GoodDerivationEssentiallyEtale
import Foliation.AllRanks.Local.GoodLocus.DerivationExtensionLocalization
import Foliation.Curves.GlobalStep.ZariskiModelSpaces
import Foliation.Statement.ProjectiveLineModel

universe u

set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.Assembly

open IsLocalRing Statement.RationalCharts Statement CompleteModels

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def integralClosureInclusion (K : IntermediateField k E) (A : Subalgebra k K) (L : IntermediateField k E) (hKL : K ≤ L) :
    A →+* integralClosureInField K A L where
  toFun a := ⟨((a : K) : E), coe_mem_integralClosureInField K A L hKL a⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

set_option maxHeartbeats 1000000 in
theorem isStronglyGood_integralClosure_chart [CharZero k] [IsAlgClosed k] [IsAlgClosed E]
    (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K))
    (A : Subalgebra k K) (hchA : Desingularization.LogRegularModels.IsAffineChart A) (L : IntermediateField k E) (hKL : K ≤ L)
    (hCfg : (integralClosureInField K A L).FG) (p : Ideal (integralClosureInField K A L)) [hp : p.IsMaximal]
    (hle : mapToExtension K A ≤ integralClosureInField K A L) (g : mapToExtension K A) (hgp : Subalgebra.inclusion hle g ∉ p)
    (hgEt : (Localization.awayMap (Subalgebra.inclusion hle).toRingHom g).Etale)
    (hGG : IsFreeStronglyGoodAtSubring F (Desingularization.LogRegularModels.localizationAt A (p.comap (integralClosureInclusion K A L hKL)))) :
    IsStronglyGood (localizeDerivationModule (logFoliationOn K F (integralClosureInField K A L) (Fin.elim0 : Fin 0 → integralClosureInField K A L)) p) := by
  classical
  haveI hpP : p.IsPrime := hp.isPrime
  haveI := hK
  set φA := integralClosureInclusion K A L hKL with hφAdef
  set P := p.comap φA with hPdef
  haveI hP : P.IsPrime := Ideal.comap_isPrime _ _
  set O := Desingularization.LogRegularModels.localizationAt A P with hOdef
  have hAO : A ≤ O := Curves.GlobalStep.le_localizationAt A P
  letI : Algebra A O := (Subalgebra.inclusion hAO).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime O P :=
    isLocalization_of_localizationSet A P O (Curves.GlobalStep.localizationSet_eq_localizationAt hP).symm hAO
  haveI : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O P
  have hOset : (O : Set K) = localizationSet k A P := (Curves.GlobalStep.localizationSet_eq_localizationAt hP).symm
  have hy : P.primeCompl ≤ p.primeCompl.comap φA := fun x hx => hx
  let φ : O →+* (Localization.AtPrime p) := IsLocalization.map (Localization.AtPrime p) φA hy
  letI : Algebra O (Localization.AtPrime p) := φ.toAlgebra
  letI : SMul O (Localization.AtPrime p) := Algebra.toSMul
  letI : Module O (Localization.AtPrime p) := Algebra.toModule
  have hφA' : ∀ a : A, algebraMap O (Localization.AtPrime p) (algebraMap A O a) =
      algebraMap (integralClosureInField K A L) (Localization.AtPrime p) (φA a) := fun a => IsLocalization.map_eq _ _
  haveI : IsScalarTower k O (Localization.AtPrime p) := IsScalarTower.of_algebraMap_eq fun c => by
    have e1 : algebraMap k O c = algebraMap A O (algebraMap k A c) := rfl
    change algebraMap k (Localization.AtPrime p) c = algebraMap O (Localization.AtPrime p) (algebraMap k O c)
    rw [e1, hφA', IsScalarTower.algebraMap_apply k (integralClosureInField K A L) (Localization.AtPrime p) c]
    rfl
  haveI : IsLocalHom (algebraMap O (Localization.AtPrime p)) := ⟨fun x hx => by
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    change IsUnit (φ _) at hx
    rw [IsLocalization.map_mk', IsLocalization.AtPrime.isUnit_mk'_iff] at hx
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    exact hx⟩

  let iA : (mapToExtension K A) ≃ₐ[k] A := (Subalgebra.equivMapOfInjective A K.val Subtype.val_injective).symm
  have hiA : ∀ t : (mapToExtension K A), (((iA t : A) : K) : E) = (t : E) := fun t => by
    conv_rhs => rw [← (Subalgebra.equivMapOfInjective A K.val Subtype.val_injective).apply_symm_apply t]
    rfl
  have hφAiA : ∀ t : (mapToExtension K A), φA (iA t) = Subalgebra.inclusion hle t := fun t => Subtype.ext (hiA t)
  let ψ : (mapToExtension K A) →+* O := (algebraMap A O).comp iA.toAlgHom.toRingHom
  have hψ : ∀ t, ψ t = algebraMap A O (iA t) := fun _ => rfl
  have hg0P : iA g ∉ P := by
    change φA (iA g) ∉ p
    rw [hφAiA]; exact hgp
  have hgO : IsUnit (ψ g) := IsLocalization.map_units O (⟨iA g, hg0P⟩ : P.primeCompl)
  have hg0 : g ≠ 0 := fun h => hgp (by rw [h, map_zero]; exact p.zero_mem)

  letI : Algebra (Localization.Away g) (Localization.Away ((Subalgebra.inclusion hle).toRingHom g)) := (Localization.awayMap (Subalgebra.inclusion hle).toRingHom g).toAlgebra
  haveI : Algebra.Etale (Localization.Away g) (Localization.Away ((Subalgebra.inclusion hle).toRingHom g)) := hgEt
  letI : Algebra (Localization.Away g) O := (IsLocalization.Away.lift g hgO).toAlgebra
  letI : Algebra (Localization.Away g) (Localization.AtPrime p) := ((algebraMap O (Localization.AtPrime p)).comp (algebraMap (Localization.Away g) O)).toAlgebra
  haveI : IsScalarTower (Localization.Away g) O (Localization.AtPrime p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hgC : IsUnit (algebraMap (integralClosureInField K A L) (Localization.AtPrime p) ((Subalgebra.inclusion hle).toRingHom g)) :=
    IsLocalization.map_units (Localization.AtPrime p) (⟨_, hgp⟩ : p.primeCompl)
  letI : Algebra (Localization.Away ((Subalgebra.inclusion hle).toRingHom g)) (Localization.AtPrime p) := (IsLocalization.Away.lift ((Subalgebra.inclusion hle).toRingHom g) hgC).toAlgebra
  haveI : IsScalarTower (Localization.Away g) (Localization.Away ((Subalgebra.inclusion hle).toRingHom g)) (Localization.AtPrime p) := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    refine RingHom.ext fun t => ?_
    change φ (IsLocalization.Away.lift g hgO (algebraMap (mapToExtension K A) (Localization.Away g) t)) =
      IsLocalization.Away.lift _ hgC (Localization.awayMap (Subalgebra.inclusion hle).toRingHom g
        (algebraMap (mapToExtension K A) (Localization.Away g) t))
    simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq, IsLocalization.Away.lift_eq]
    change φ (algebraMap A O (iA t)) = _
    exact (hφA' (iA t)).trans (congrArg _ (hφAiA t))

  have hinjψ : Function.Injective ψ := fun a b h =>
    iA.injective (Subalgebra.inclusion_injective hAO h)
  haveI : IsLocalization ((IsUnit.submonoid O).comap (algebraMap (Localization.Away g) O)) O := by
    refine Curves.GaloisCharts.isLocalization_unitsComap_of_surj (Curves.GaloisCharts.away_lift_injective g hg0 ψ hinjψ hgO) fun t => ?_
    have ht : (t : K) ∈ localizationSet k A P := by rw [← hOset]; exact t.2
    obtain ⟨a, b, hb, hab⟩ := ht
    refine ⟨algebraMap (mapToExtension K A) (Localization.Away g) (iA.symm a), algebraMap (mapToExtension K A) (Localization.Away g) (iA.symm b), ?_, ?_⟩
    · change IsUnit (IsLocalization.Away.lift g hgO (algebraMap (mapToExtension K A) _ (iA.symm b)))
      rw [IsLocalization.Away.lift_eq, hψ, AlgEquiv.apply_symm_apply]
      exact IsLocalization.map_units O (⟨b, hb⟩ : P.primeCompl)
    · change t * IsLocalization.Away.lift g hgO (algebraMap (mapToExtension K A) _ (iA.symm b)) =
        IsLocalization.Away.lift g hgO (algebraMap (mapToExtension K A) _ (iA.symm a))
      rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, hψ, hψ, AlgEquiv.apply_symm_apply,
        AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      have hb0 : (b : K) ≠ 0 := Curves.GaloisCharts.coe_ne_zero_of_notMem hb
      change (t : K) * (b : K) = (a : K)
      rw [hab, div_mul_cancel₀ _ hb0]
  have hinjC : Function.Injective (algebraMap (integralClosureInField K A L) (Localization.AtPrime p)) :=
    IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  have hgC0 : (Subalgebra.inclusion hle).toRingHom g ≠ 0 := fun h => hgp (by
    change (Subalgebra.inclusion hle).toRingHom g ∈ p
    rw [h]; exact p.zero_mem)
  haveI : IsLocalization ((IsUnit.submonoid (Localization.AtPrime p)).comap (algebraMap (Localization.Away ((Subalgebra.inclusion hle).toRingHom g)) (Localization.AtPrime p))) (Localization.AtPrime p) := by
    refine Curves.GaloisCharts.isLocalization_unitsComap_of_surj (Curves.GaloisCharts.away_lift_injective _ hgC0 _ hinjC hgC) fun t => ?_
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj p.primeCompl t
    refine ⟨algebraMap (integralClosureInField K A L) (Localization.Away ((Subalgebra.inclusion hle).toRingHom g)) c, algebraMap (integralClosureInField K A L) (Localization.Away ((Subalgebra.inclusion hle).toRingHom g)) s, ?_, ?_⟩
    · change IsUnit (IsLocalization.Away.lift _ hgC (algebraMap (integralClosureInField K A L) _ (s : (integralClosureInField K A L))))
      rw [IsLocalization.Away.lift_eq]
      exact IsLocalization.map_units (Localization.AtPrime p) s
    · change t * IsLocalization.Away.lift _ hgC (algebraMap (integralClosureInField K A L) _ (s : (integralClosureInField K A L))) =
        IsLocalization.Away.lift _ hgC (algebraMap (integralClosureInField K A L) _ c)
      rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
      exact hcs
  obtain ⟨hflat, hmEq⟩ := Curves.GaloisCharts.flat_and_map_maximalIdeal_of_etale_localizations (Af := (Localization.Away g)) (Bf := (Localization.Away ((Subalgebra.inclusion hle).toRingHom g))) (S := O) (R := (Localization.AtPrime p))
    ((IsUnit.submonoid O).comap (algebraMap (Localization.Away g) O)) ((IsUnit.submonoid (Localization.AtPrime p)).comap (algebraMap (Localization.Away ((Subalgebra.inclusion hle).toRingHom g)) (Localization.AtPrime p)))
  haveI := hflat
  haveI : Algebra.FormallyEtale O (Localization.AtPrime p) := Curves.GaloisCharts.formallyEtale_of_localizations_of_etale (Af := (Localization.Away g)) (Bf := (Localization.Away ((Subalgebra.inclusion hle).toRingHom g))) (S := O)
    (R := (Localization.AtPrime p)) ((IsUnit.submonoid O).comap (algebraMap (Localization.Away g) O)) ((IsUnit.submonoid (Localization.AtPrime p)).comap (algebraMap (Localization.Away ((Subalgebra.inclusion hle).toRingHom g)) (Localization.AtPrime p)))

  have hm : ∀ y ∈ maximalIdeal (Localization.AtPrime p), y ∈ (maximalIdeal O).map (algebraMap O (Localization.AtPrime p)) := fun y hy => by
    rw [hmEq]; exact hy
  haveI : Module.FaithfullyFlat O (Localization.AtPrime p) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hm2 : ∀ z : O, algebraMap O (Localization.AtPrime p) z ∈ maximalIdeal (Localization.AtPrime p) ^ 2 → z ∈ maximalIdeal O ^ 2 := by
    intro z hz
    rw [← hmEq, ← Ideal.map_pow] at hz
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := (Localization.AtPrime p)) (maximalIdeal O ^ 2)]
    exact hz
  haveI : Algebra.FiniteType k (integralClosureInField K A L) := (Subalgebra.fg_iff_finiteType _).1 hCfg
  have hres : ∀ y : (Localization.AtPrime p), ∃ z : O, y - algebraMap O (Localization.AtPrime p) z ∈ maximalIdeal (Localization.AtPrime p) := by
    intro y
    obtain ⟨c, hc⟩ := Local.GoodLocus.residue_algebraMap_surjective_of_isMaximal (k := k) (B := (integralClosureInField K A L)) (p := p) hp (residue (Localization.AtPrime p) y)
    refine ⟨algebraMap k O c, ?_⟩
    rw [← IsScalarTower.algebraMap_apply k O (Localization.AtPrime p) c, ← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc.symm

  obtain ⟨s, hs⟩ := hchA.1
  let x : Fin s.card → K := fun i => (s.equivFin.symm i : K)
  have hx : Algebra.adjoin k (Set.range x) = A := by
    have e : Set.range x = (s : Set K) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
      · intro hz; exact ⟨s.equivFin ⟨z, hz⟩, by simp [x]⟩
    rw [e, hs]
  have hO : ∀ z ∈ O, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ b⁻¹ ∈ O ∧ z = a / b := by
    intro z hz
    have hz' : z ∈ localizationSet k A P := by rw [← hOset]; exact hz
    obtain ⟨a, b, hb, hab⟩ := hz'
    exact ⟨a, a.2, b, b.2, Curves.GaloisCharts.coe_ne_zero_of_notMem hb,
      Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩), hab⟩
  exact isStronglyGood_localization_of_chart K F A x hx hchA.2.1 O hAO hO hGG (integralClosureInField K A L) hCfg
    (fun a ha => coe_mem_integralClosureInField K A L hKL ⟨a, ha⟩) p (fun a ha => hφA' ⟨a, ha⟩) hres hm hm2

end Foliation.AllRanks.Global.Assembly
