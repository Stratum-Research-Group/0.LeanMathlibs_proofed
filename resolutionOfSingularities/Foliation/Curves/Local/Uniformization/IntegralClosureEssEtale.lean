import Foliation.Curves.Local.Uniformization.SubalgebraInterField
import Foliation.Algebra.FaithfullyFlatDescentStatement
import Foliation.Algebra.EssentiallyEtaleStatements
import Foliation.Algebra.UnramifiedOverNormalEtaleStatement
import Foliation.Algebra.InertiaFieldCriterionStatement
import Foliation.Algebra.IntegralClosureFiniteStatement
import Foliation.Algebra.ZariskiMainTheoremLocalEtaleStatement
import Foliation.Algebra.FaithfullyFlatDescent
import Foliation.Algebra.IntegralClosureFinite
import Foliation.Algebra.ZariskiMainTheoremLocalEtale
import Foliation.Algebra.InertiaFieldDescent

universe u

namespace Foliation.Curves.Local.Uniformization

open IsLocalRing Algebra

variable {P K L : Type u} [CommRing P] [Field K] [Field L] [Algebra P K] [Algebra P L]
  [Algebra K L] [IsScalarTower P K L]

def contractedMaximalIdeal (R : Subalgebra P L) [IsLocalRing R] (Kt : IntermediateField K L)
    (h : integralClosureIn P Kt ≤ R) : Ideal (integralClosureIn P Kt) :=
  (maximalIdeal R).comap (Subalgebra.inclusion h)

instance instIsPrimeContractionToIntegralClosureIn (R : Subalgebra P L) [IsLocalRing R] (Kt : IntermediateField K L)
    (h : integralClosureIn P Kt ≤ R) : (contractedMaximalIdeal R Kt h).IsPrime :=
  Ideal.comap_isPrime _ _

lemma mem_contractedMaximalIdeal_iff (R : Subalgebra P L) [IsLocalRing R] (Kt : IntermediateField K L)
    (h : integralClosureIn P Kt ≤ R) (x : integralClosureIn P Kt) :
    x ∈ contractedMaximalIdeal R Kt h ↔ (x : L) ∈ integralClosureInterMaximalIdeal R Kt :=
  ⟨fun hx => ⟨x.2, h x.2, hx⟩, fun ⟨_, _, hx⟩ => hx⟩

lemma essentiallyEtale_localization_contractedMaximalIdeal [IsDomain P] [IsNoetherianRing P] [IsIntegrallyClosed P] [IsLocalRing P]
    [IsFractionRing P K] [CharZero K]
    (R : Subalgebra P L) [IsLocalRing R] (hR : LocalIndEtale P R)
    (Kt : IntermediateField K L) [FiniteDimensional K Kt]
    (hKR : ∀ x ∈ Kt, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x * b = a) (hPR : integralClosureIn P Kt ≤ R)
    (hE28n : EssentiallyEtaleOverNormalIsNormal.{u}) (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : UnramifiedDescendsIntegralClosure.{u})
    (hE31 : IntegralClosureFiniteCharZero.{u}) (hZMT : ZariskiMainLocalEtale.{u}) :
    EssentiallyEtale P (Localization.AtPrime (contractedMaximalIdeal R Kt hPR)) := by
  classical
  obtain ⟨hPRloc, ι, Rα, hdir, hcov, hα⟩ := hR

  let bK := Module.finBasis K Kt
  have hj : ∀ j, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ (bK j : L) * b = a := fun j => hKR _ (bK j).2
  choose a ha b hb hb0 hab using hj
  let s : Finset R := Finset.univ.image (fun j => (⟨a j, ha j⟩ : R)) ∪
    Finset.univ.image (fun j => (⟨b j, hb j⟩ : R))
  obtain ⟨i, hi⟩ := exists_forall_mem_of_directed Rα hdir hcov s
  obtain ⟨hloc, hess⟩ := hα i

  let Bl : Subalgebra P L := (Rα i).map R.val
  let eB : Rα i ≃ₐ[P] Bl := Subalgebra.equivMapOfInjective (Rα i) R.val Subtype.val_injective
  have hessB : EssentiallyEtale P Bl := essentiallyEtale_of_algEquiv hess eB
  have : IsLocalRing Bl := isLocalRing_of_essentiallyEtale hessB
  have : IsIntegrallyClosed Bl := hE28n P Bl hessB
  have : Algebra.FormallyEtale P Bl := formallyEtale_of_essentiallyEtale hessB
  have : Algebra.EssFiniteType P Bl := essFiniteType_of_essentiallyEtale hessB
  have hBlR : Bl ≤ R := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hmemBl : ∀ r : R, r ∈ Rα i → (r : L) ∈ Bl := fun r hr => ⟨r, hr, rfl⟩

  have hmB : ∀ (x : L) (hx : x ∈ Bl),
      (⟨x, hx⟩ : Bl) ∈ maximalIdeal Bl ↔ (⟨x, hBlR hx⟩ : R) ∈ maximalIdeal R := by
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff, not_iff_not]
    constructor
    · intro hu
      exact hu.map (Subalgebra.inclusion hBlR)
    · intro hu
      obtain ⟨y, hy, rfl⟩ := hx
      have h1 : IsUnit ((Rα i).val ⟨y, hy⟩) := by simpa using hu
      have h2 : IsUnit (⟨y, hy⟩ : Rα i) := isUnit_of_map_unit (Rα i).val _ h1
      have h3 := h2.map eB
      convert h3 using 1
      exact Subtype.ext rfl

  have hintK : ∀ y : Bl, IsIntegral K (y : L) := by
    intro y
    obtain ⟨x, t, hx, ht, htm, hyt⟩ := hZMT P Bl hessB y
    have ht0 : (t : L) ≠ 0 := by
      intro h0
      apply htm
      have : t = 0 := Subtype.ext h0
      rw [this]; exact zero_mem _
    have hxL : IsIntegral K (x : L) := ((hx.map Bl.val).tower_top (A := K))
    have htL : IsIntegral K (t : L) := ((ht.map Bl.val).tower_top (A := K))
    have : (y : L) = (x : L) * (t : L)⁻¹ := by
      rw [← hyt]; simp [mul_assoc, mul_inv_cancel₀ ht0]
    rw [this]
    exact (hxL.isAlgebraic.mul htL.isAlgebraic.inv).isIntegral

  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff P Bl).1 (inferInstance : Algebra.EssFiniteType P Bl)
  let F2 : IntermediateField K L := IntermediateField.adjoin K ((σ.image (fun y : Bl => (y : L)) : Finset L) : Set L)
  have : FiniteDimensional K F2 := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact hintK y
  have hadj : ∀ z ∈ Algebra.adjoin P (σ : Set Bl), (z : L) ∈ F2 := by
    intro z hz
    have : Algebra.adjoin P (σ : Set Bl) ≤ (F2.toSubalgebra.restrictScalars P).comap Bl.val := by
      refine Algebra.adjoin_le fun y hy => ?_
      exact IntermediateField.subset_adjoin K _
        (Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, Finset.mem_coe.1 hy, rfl⟩))
    exact this hz
  have hBlF2 : ∀ x ∈ Bl, x ∈ F2 := by
    intro x hx
    obtain ⟨t, ht, htu, hyt⟩ := hσ ⟨x, hx⟩
    have ht0 : (t : L) ≠ 0 := by
      intro h0
      have : t = 0 := Subtype.ext h0
      rw [this] at htu; exact not_isUnit_zero htu
    have h1 := hadj _ hyt
    have h2 := hadj _ ht
    have : x = ((⟨x, hx⟩ * t : Bl) : L) / (t : L) := by
      simp [mul_div_assoc, div_self ht0]
    rw [this]; exact div_mem h1 h2
  have hKtF2 : Kt ≤ F2 := by
    intro x hx
    have hbj : ∀ j, (bK j : L) ∈ F2 := by
      intro j
      have haj : a j ∈ Bl := hmemBl ⟨a j, ha j⟩ (hi _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)))
      have hbj' : b j ∈ Bl := hmemBl ⟨b j, hb j⟩ (hi _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)))
      have : (bK j : L) = a j / b j := by rw [← hab j, mul_div_assoc, div_self (hb0 j), mul_one]
      rw [this]; exact div_mem (hBlF2 _ haj) (hBlF2 _ hbj')
    have hsum := congrArg (fun y : Kt => (y : L)) (bK.sum_repr ⟨x, hx⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hsum
    rw [← hsum]
    exact F2.sum_mem fun j _ => F2.smul_mem (hbj j)

  have hF2frac : ∀ x ∈ F2, ∃ c ∈ Bl, ∃ d ∈ Bl, d ≠ 0 ∧ x * d = c := by
    intro x hx
    have : F2 ≤ fracFieldOfSubalgebra (K := K) Bl := by
      refine IntermediateField.adjoin_le_iff.2 fun y hy => ?_
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact mem_fracFieldOfSubalgebra_of_mem Bl _ y.2
    exact this hx
  have hB2Bl : integralClosureIn P F2 ≤ Bl := by
    intro x hx
    obtain ⟨hint, hxF⟩ := mem_integralClosureIn.1 hx
    obtain ⟨c, hc, d, hd, hd0, hcd⟩ := hF2frac x hxF
    exact mem_of_isIntegral_of_mul_eq Bl hc hd hd0 hcd hint.tower_top
  let q2 : Ideal (integralClosureIn P F2) := (maximalIdeal Bl).comap (Subalgebra.inclusion hB2Bl)
  let _ : Algebra (integralClosureIn P F2) Bl := (Subalgebra.inclusion hB2Bl).toAlgebra
  have : IsScalarTower P (integralClosureIn P F2) Bl := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hloc2 : IsLocalization q2.primeCompl Bl := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      exact IsLocalRing.notMem_maximalIdeal.1 hy
    · intro z
      obtain ⟨x, t, hx, ht, htm, hzt⟩ := hZMT P Bl hessB z
      have hx2 : (x : L) ∈ integralClosureIn P F2 := mem_integralClosureIn.2 ⟨hx.map Bl.val, hBlF2 _ x.2⟩
      have ht2 : (t : L) ∈ integralClosureIn P F2 := mem_integralClosureIn.2 ⟨ht.map Bl.val, hBlF2 _ t.2⟩
      have htm' : (⟨t, ht2⟩ : integralClosureIn P F2) ∈ q2.primeCompl := by
        change Subalgebra.inclusion hB2Bl ⟨t, ht2⟩ ∉ maximalIdeal Bl
        exact htm
      exact ⟨⟨⟨x, hx2⟩, ⟨⟨t, ht2⟩, htm'⟩⟩, hzt⟩
    · intro x y hxy
      refine ⟨1, ?_⟩
      have h := congrArg (fun w : Bl => (w : L)) hxy
      have : x = y := Subtype.ext h
      rw [this]
  let e2 : Localization.AtPrime q2 ≃ₐ[integralClosureIn P F2] Bl :=
    IsLocalization.algEquiv q2.primeCompl (Localization.AtPrime q2) Bl
  have hU2 : Algebra.FormallyUnramified P (Localization.AtPrime q2) :=
    Algebra.FormallyUnramified.of_equiv (e2.restrictScalars P).symm

  have hU1 : Algebra.FormallyUnramified P (Localization.AtPrime (contractedMaximalIdeal R Kt hPR)) := by
    refine hE30 P K L Kt F2 hKtF2 q2 (contractedMaximalIdeal R Kt hPR) (fun x => ?_) hU2
    have hx2 : (x : L) ∈ Bl := hB2Bl (integralClosureIn_mono hKtF2 x.2)
    exact (hmB _ hx2).symm

  have : Module.Finite P (integralClosureIn P Kt) := hE31 P K L Kt
  have : Algebra.EssFiniteType P (Localization.AtPrime (contractedMaximalIdeal R Kt hPR)) :=
    Algebra.EssFiniteType.comp P (integralClosureIn P Kt) _

  have hinjL : Function.Injective (algebraMap P L) := by
    rw [IsScalarTower.algebraMap_eq P K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective P K)
  have hinj : Function.Injective (algebraMap P (Localization.AtPrime (contractedMaximalIdeal R Kt hPR))) := by
    rw [IsScalarTower.algebraMap_eq P (integralClosureIn P Kt)]
    refine (IsLocalization.injective (Localization.AtPrime (contractedMaximalIdeal R Kt hPR))
      (contractedMaximalIdeal R Kt hPR).primeCompl_le_nonZeroDivisors).comp ?_
    intro x y hxy
    exact hinjL (congrArg Subtype.val hxy)
  have hlocal : IsLocalHom (algebraMap P (Localization.AtPrime (contractedMaximalIdeal R Kt hPR))) := by
    refine ⟨fun p hp => ?_⟩
    rw [IsScalarTower.algebraMap_apply P (integralClosureIn P Kt)] at hp
    have h1 := (IsLocalization.AtPrime.isUnit_to_map_iff _ (contractedMaximalIdeal R Kt hPR) _).1 hp
    have h2 : IsUnit (algebraMap P R p) := by
      have := IsLocalRing.notMem_maximalIdeal.1 h1
      convert this using 1
      exact Subtype.ext rfl
    exact isUnit_of_map_unit (algebraMap P R) p h2
  exact hE29 P _ hinj hlocal inferInstance hU1

theorem essentiallyEtale_inter_of_localIndEtale
    [IsDomain P] [IsRegularLocalRing P] [IsIntegrallyClosed P] [Algebra ℚ P] [IsFractionRing P K]
    (R : Subalgebra P L) [IsLocalRing R] [IsIntegrallyClosed R] (hR : LocalIndEtale P R)
    (Kt : IntermediateField K L) [FiniteDimensional K Kt]
    (hKR : ∀ x ∈ Kt, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x * b = a)
    (hE27 : FaithfullyFlatDescentDivisibilityIdeals.{u}) (hE28 : FaithfullyFlatLocalIndEtaleOverEssentiallyEtale.{u}) (hE28n : EssentiallyEtaleOverNormalIsNormal.{u})
    (hE28r : EssentiallyEtaleOverRegularIsRegular.{u}) (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : UnramifiedDescendsIntegralClosure.{u})
    (hE31 : IntegralClosureFiniteCharZero.{u}) (hZMT : ZariskiMainLocalEtale.{u}) :
    integralClosureIn P Kt ≤ R ∧
    (∃ nn : Ideal (integralClosureIn P Kt), nn.IsPrime ∧
      (∀ x : integralClosureIn P Kt, x ∈ nn ↔ (x : L) ∈ integralClosureInterMaximalIdeal R Kt) ∧
      (subalgebraInterField R Kt : Set L) =
        {z | ∃ a ∈ integralClosureIn P Kt, ∃ b ∈ integralClosureIn P Kt, b ∉ integralClosureInterMaximalIdeal R Kt ∧ z * b = a}) ∧
    EssentiallyEtale P (subalgebraInterField R Kt) ∧ Algebra.FormallyEtale P (subalgebraInterField R Kt) ∧
    Algebra.EssFiniteType P (subalgebraInterField R Kt) ∧
    IsRegularLocalRing (subalgebraInterField R Kt) ∧
    (maximalIdeal P).map (algebraMap P (subalgebraInterField R Kt)) = maximalIdeal (subalgebraInterField R Kt) ∧
    (maximalIdeal (subalgebraInterField R Kt)).map (algebraMap (subalgebraInterField R Kt) R) = maximalIdeal R ∧
    Module.FaithfullyFlat (subalgebraInterField R Kt) R := by
  classical
  have : CharZero K := charZero_fractionField_of_algebraRat (P := P)

  have hPR : integralClosureIn P Kt ≤ R := integralClosureIn_le_of_isIntegrallyClosed R Kt hKR

  have hA := essentiallyEtale_localization_contractedMaximalIdeal R hR Kt hKR hPR hE28n hE29 hE30 hE31 hZMT
  set nn := contractedMaximalIdeal R Kt hPR with hnn
  let A := Localization.AtPrime nn
  have hinjL : Function.Injective (algebraMap P L) := by
    rw [IsScalarTower.algebraMap_eq P K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective P K)

  let incl : integralClosureIn P Kt →+* R := (Subalgebra.inclusion hPR).toRingHom
  have hunits : ∀ y : nn.primeCompl, IsUnit (incl y) :=
    fun y => IsLocalRing.notMem_maximalIdeal.1 y.2
  let ιR : A →+* R := IsLocalization.lift hunits
  let _ : Algebra A R := ιR.toAlgebra
  have hιeq : ∀ x : integralClosureIn P Kt, ((ιR (algebraMap _ A x) : R) : L) = (x : L) := by
    intro x
    simp only [ιR, IsLocalization.lift_eq]
    rfl
  have : IsScalarTower P A R := IsScalarTower.of_algebraMap_eq fun p => by
    apply Subtype.ext
    change (algebraMap P R p : L) = ((ιR (algebraMap P A p) : R) : L)
    rw [IsScalarTower.algebraMap_apply P (integralClosureIn P Kt) A, hιeq]
    rfl
  have hιmk : ∀ (x : integralClosureIn P Kt) (s : nn.primeCompl),
      ((ιR (IsLocalization.mk' A x s) : R) : L) * ((s : integralClosureIn P Kt) : L) = (x : L) := by
    intro x s
    have h := congrArg (fun w => ((ιR w : R) : L)) (IsLocalization.mk'_spec A x s)
    simp only [map_mul, Subalgebra.coe_mul] at h
    rw [hιeq, hιeq] at h
    exact h
  have hs0 : ∀ s : nn.primeCompl, ((s : integralClosureIn P Kt) : L) ≠ 0 := by
    intro s h0
    apply s.2
    change (Subalgebra.inclusion hPR (s : integralClosureIn P Kt)) ∈ maximalIdeal R
    have : Subalgebra.inclusion hPR (s : integralClosureIn P Kt) = 0 := Subtype.ext h0
    rw [this]; exact zero_mem _
  have hlocA : IsLocalHom (algebraMap A R) := by
    refine ⟨fun c hc => ?_⟩
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.mk'_surjective nn.primeCompl c
    dsimp only at hxs; subst hxs
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    change _ ∉ maximalIdeal R
    rw [IsLocalRing.notMem_maximalIdeal]
    have hsu : IsUnit (Subalgebra.inclusion hPR (s : integralClosureIn P Kt)) :=
      IsLocalRing.notMem_maximalIdeal.1 s.2
    have : Subalgebra.inclusion hPR x =
        algebraMap A R (IsLocalization.mk' A x s) * Subalgebra.inclusion hPR (s : integralClosureIn P Kt) :=
      Subtype.ext (hιmk x s).symm
    rw [this]; exact hc.mul hsu
  have hFFA : Module.FaithfullyFlat A R := hE28 P A R hA hR hlocA
  have hdiv := (hE27 A R).1

  have hset : (subalgebraInterField R Kt : Set L) =
      {z | ∃ a ∈ integralClosureIn P Kt, ∃ b ∈ integralClosureIn P Kt, b ∉ integralClosureInterMaximalIdeal R Kt ∧ z * b = a} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzR, hzK⟩ := mem_subalgebraInterField.1 hz
      have hzint : IsIntegral K z := by
        have : IsIntegral K (⟨z, hzK⟩ : Kt) := Algebra.IsIntegral.isIntegral _
        exact this.map Kt.val
      have halg : IsAlgebraic P z := (IsFractionRing.isAlgebraic_iff P K L).2 hzint.isAlgebraic
      obtain ⟨d, hd0, hdint⟩ := halg.exists_integral_multiple
      have hxmem : d • z ∈ integralClosureIn P Kt :=
        mem_integralClosureIn.2 ⟨hdint, (Kt.toSubalgebra.restrictScalars P).smul_mem hzK d⟩
      let xP : integralClosureIn P Kt := ⟨d • z, hxmem⟩
      have h2 : ((ιR (algebraMap P A d) : R) : L) = algebraMap P L d := by
        have := congrArg (fun w : R => (w : L)) (IsScalarTower.algebraMap_apply P A R d).symm
        exact this
      have hdvd : algebraMap A R (algebraMap P A d) ∣ algebraMap A R (algebraMap _ A xP) := by
        refine ⟨⟨z, hzR⟩, Subtype.ext ?_⟩
        change ((ιR (algebraMap _ A xP) : R) : L) = ((ιR (algebraMap P A d) : R) : L) * z
        rw [hιeq, h2]
        simp [xP, Algebra.smul_def]
      obtain ⟨c, hc⟩ := hdiv _ _ hdvd
      obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.mk'_surjective nn.primeCompl c
      dsimp only at hxs; subst hxs
      have h1 := congrArg (fun w => ((ιR w : R) : L)) hc
      simp only [map_mul] at h1
      rw [Subalgebra.coe_mul, hιeq] at h1
      rw [h2] at h1
      refine ⟨a, a.2, s, (s : integralClosureIn P Kt).2, ?_, ?_⟩
      · rw [← mem_contractedMaximalIdeal_iff R Kt hPR]; exact s.2
      · have hd0' : algebraMap P L d ≠ 0 := fun h => hd0 (hinjL (by simpa using h))
        apply mul_left_cancel₀ hd0'
        have h3 := hιmk a s
        have : (xP : L) = algebraMap P L d * z := by simp [xP, Algebra.smul_def]
        rw [this] at h1
        calc algebraMap P L d * (z * ((s : integralClosureIn P Kt) : L))
            = (algebraMap P L d * z) * ((s : integralClosureIn P Kt) : L) := by ring
          _ = algebraMap P L d * ((ιR (IsLocalization.mk' A a s) : R) : L) *
              ((s : integralClosureIn P Kt) : L) := by rw [h1]
          _ = algebraMap P L d * (a : L) := by rw [mul_assoc, h3]
    · rintro ⟨a, ha, b, hb, hbn, hzb⟩
      have hbR : b ∈ R := hPR hb
      have hbu : IsUnit (⟨b, hbR⟩ : R) := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        exact fun hm => hbn ⟨hb, hbR, hm⟩
      have hb0 : b ≠ 0 := by
        intro h0
        have : (⟨b, hbR⟩ : R) = 0 := Subtype.ext h0
        rw [this] at hbu; exact not_isUnit_zero hbu
      have hzeq : z = a * b⁻¹ := by rw [← hzb, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
      refine mem_subalgebraInterField.2 ⟨?_, ?_⟩
      · rw [hzeq]; exact R.mul_mem (hPR ha) (coe_inv_mem_of_isUnit hbu)
      · rw [hzeq]
        exact Kt.mul_mem (mem_integralClosureIn.1 ha).2 (Kt.inv_mem (mem_integralClosureIn.1 hb).2)

  let ιL : A →ₐ[P] L := R.val.comp (IsScalarTower.toAlgHom P A R)
  have hιL : ∀ (x : integralClosureIn P Kt) (s : nn.primeCompl),
      ιL (IsLocalization.mk' A x s) * ((s : integralClosureIn P Kt) : L) = (x : L) := hιmk
  have hinjA : Function.Injective ιL := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.mk'_surjective nn.primeCompl c
    dsimp only at hxs; subst hxs
    have h := hιL x s
    rw [hc, zero_mul] at h
    have : x = 0 := Subtype.ext h.symm
    rw [this, IsLocalization.mk'_zero]
  have hrange : ιL.range = subalgebraInterField R Kt := by
    apply SetLike.coe_injective
    rw [hset, AlgHom.coe_range]
    ext z
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.mk'_surjective nn.primeCompl c
      dsimp only at hxs; subst hxs
      refine ⟨x, x.2, s, (s : integralClosureIn P Kt).2, ?_, hιL x s⟩
      rw [← mem_contractedMaximalIdeal_iff R Kt hPR]; exact s.2
    · rintro ⟨a, ha, b, hb, hbn, hzb⟩
      have hbc : (⟨b, hb⟩ : integralClosureIn P Kt) ∈ nn.primeCompl := by
        change _ ∉ nn
        rw [mem_contractedMaximalIdeal_iff]; exact hbn
      refine ⟨IsLocalization.mk' A (⟨a, ha⟩ : integralClosureIn P Kt) ⟨⟨b, hb⟩, hbc⟩, ?_⟩
      have h := hιL ⟨a, ha⟩ ⟨⟨b, hb⟩, hbc⟩
      have hb0 := hs0 ⟨⟨b, hb⟩, hbc⟩
      apply mul_right_cancel₀ hb0
      rw [h]; exact hzb.symm
  let e : A ≃ₐ[P] subalgebraInterField R Kt :=
    (AlgEquiv.ofInjective ιL hinjA).trans (Subalgebra.equivOfEq _ _ hrange)
  have hS : EssentiallyEtale P (subalgebraInterField R Kt) := essentiallyEtale_of_algEquiv hA e
  have : Algebra.FormallyEtale P (subalgebraInterField R Kt) := formallyEtale_of_essentiallyEtale hS
  have : Algebra.EssFiniteType P (subalgebraInterField R Kt) := essFiniteType_of_essentiallyEtale hS
  have hPRloc : IsLocalHom (algebraMap P R) := hR.1
  have hlocPS : IsLocalHom (algebraMap P (subalgebraInterField R Kt)) := ⟨fun p hp => by
    have := hp.map (algebraMap (subalgebraInterField R Kt) R)
    rw [← IsScalarTower.algebraMap_apply] at this
    exact isUnit_of_map_unit (algebraMap P R) p this⟩
  have hlocSR : IsLocalHom (algebraMap (subalgebraInterField R Kt) R) := ⟨fun c hc => by
    have hinv := coe_inv_mem_of_isUnit hc
    have hc0 : (c : L) ≠ 0 := by
      intro h0
      have h1 : algebraMap (subalgebraInterField R Kt) R c = 0 := Subtype.ext h0
      rw [h1] at hc; exact not_isUnit_zero hc
    have hmem : (c : L)⁻¹ ∈ subalgebraInterField R Kt := mem_subalgebraInterField.2 ⟨hinv, Kt.inv_mem (mem_subalgebraInterField.1 c.2).2⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    simp [mul_inv_cancel₀ hc0]⟩
  have hmS : (maximalIdeal P).map (algebraMap P (subalgebraInterField R Kt)) = maximalIdeal (subalgebraInterField R Kt) :=
    Algebra.FormallyUnramified.map_maximalIdeal
  refine ⟨hPR, ⟨nn, inferInstance, mem_contractedMaximalIdeal_iff R Kt hPR, hset⟩, hS, inferInstance,
    inferInstance, hE28r P _ hlocPS hS, hmS, ?_, hE28 P _ R hS hR hlocSR⟩
  rw [← hmS, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  exact map_maximalIdeal_of_localIndEtale hR

theorem essentiallyEtale_inter_of_localIndEtale_of_inertiaField
    [IsDomain P] [IsRegularLocalRing P] [IsIntegrallyClosed P] [Algebra ℚ P] [IsFractionRing P K]
    (R : Subalgebra P L) [IsLocalRing R] [IsIntegrallyClosed R] (hR : LocalIndEtale P R)
    (Kt : IntermediateField K L) [FiniteDimensional K Kt]
    (hKR : ∀ x ∈ Kt, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x * b = a)
    (hE28 : FaithfullyFlatLocalIndEtaleOverEssentiallyEtale.{u}) (hE28n : EssentiallyEtaleOverNormalIsNormal.{u}) (hE28r : EssentiallyEtaleOverRegularIsRegular.{u})
    (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : UnramifiedIffLeInertiaField.{u}) :
    integralClosureIn P Kt ≤ R ∧
    (∃ nn : Ideal (integralClosureIn P Kt), nn.IsPrime ∧
      (∀ x : integralClosureIn P Kt, x ∈ nn ↔ (x : L) ∈ integralClosureInterMaximalIdeal R Kt) ∧
      (subalgebraInterField R Kt : Set L) =
        {z | ∃ a ∈ integralClosureIn P Kt, ∃ b ∈ integralClosureIn P Kt, b ∉ integralClosureInterMaximalIdeal R Kt ∧ z * b = a}) ∧
    EssentiallyEtale P (subalgebraInterField R Kt) ∧ Algebra.FormallyEtale P (subalgebraInterField R Kt) ∧
    Algebra.EssFiniteType P (subalgebraInterField R Kt) ∧
    IsRegularLocalRing (subalgebraInterField R Kt) ∧
    (maximalIdeal P).map (algebraMap P (subalgebraInterField R Kt)) = maximalIdeal (subalgebraInterField R Kt) ∧
    (maximalIdeal (subalgebraInterField R Kt)).map (algebraMap (subalgebraInterField R Kt) R) = maximalIdeal R ∧
    Module.FaithfullyFlat (subalgebraInterField R Kt) R :=
  essentiallyEtale_inter_of_localIndEtale R hR Kt hKR faithfullyFlatDescentDivisibilityIdeals hE28 hE28n hE28r hE29 (unramifiedDescendsIntegralClosure_of_unramifiedIffLeInertiaField hE30)
    integralClosureFiniteCharZero zariskiMainLocalEtale

section SatisfiableOverRationals

theorem essentiallyEtale_inter_hypotheses_satisfiable :
    ∃ (R : Subalgebra ℚ ℚ) (_ : IsLocalRing R) (_ : IsIntegrallyClosed R)
      (Kt : IntermediateField ℚ ℚ), LocalIndEtale ℚ R ∧ FiniteDimensional ℚ Kt ∧
      ∀ x ∈ Kt, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x * b = a := by
  let eR : (⊤ : Subalgebra ℚ ℚ) ≃ₐ[ℚ] ℚ := Subalgebra.topEquiv
  have hloc : IsLocalRing (⊤ : Subalgebra ℚ ℚ) := eR.toRingEquiv.symm.isLocalRing
  have hic : IsIntegrallyClosed (⊤ : Subalgebra ℚ ℚ) := IsIntegrallyClosed.of_equiv eR.toRingEquiv.symm
  refine ⟨⊤, hloc, hic, ⊥, ⟨⟨fun x hx => ?_⟩, PUnit.{1}, fun _ => ⊤, fun _ _ => ⟨PUnit.unit, le_rfl, le_rfl⟩,
    fun r => ⟨PUnit.unit, Algebra.mem_top⟩, fun _ => ⟨⟨fun y hy => ?_⟩, ?_⟩⟩, inferInstance,
    fun x _ => ⟨x, Algebra.mem_top, 1, Algebra.mem_top, one_ne_zero, mul_one x⟩⟩
  · by_cases h : x = 0
    · subst h; simp at hx
    · exact isUnit_iff_ne_zero.2 h
  · obtain ⟨z, hz⟩ := hy.exists_right_inv
    refine isUnit_iff_exists_inv.2 ⟨⟨z, Algebra.mem_top⟩, Subtype.ext ?_⟩
    exact hz
  · have hQ : (⊥ : Ideal ℚ).primeCompl ≤ IsUnit.submonoid ℚ := fun x hx =>
      isUnit_iff_ne_zero.2 (fun h => hx (by simp [h]))
    let e1 : ℚ ≃ₐ[ℚ] Localization.AtPrime (⊥ : Ideal ℚ) :=
      IsLocalization.atUnits ℚ (⊥ : Ideal ℚ).primeCompl hQ
    exact ⟨ℚ, _, _, inferInstance, ⊥, inferInstance,
      ⟨e1.symm.trans (eR.symm.trans Subalgebra.topEquiv.symm)⟩⟩

example (hE27 : FaithfullyFlatDescentDivisibilityIdeals.{0}) (hE28 : FaithfullyFlatLocalIndEtaleOverEssentiallyEtale.{0}) (hE28n : EssentiallyEtaleOverNormalIsNormal.{0})
    (hE28r : EssentiallyEtaleOverRegularIsRegular.{0}) (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{0}) (hE30 : UnramifiedDescendsIntegralClosure.{0})
    (hE31 : IntegralClosureFiniteCharZero.{0}) (hZMT : ZariskiMainLocalEtale.{0}) : True := by
  obtain ⟨R, _, _, Kt, hR, _, hKR⟩ := essentiallyEtale_inter_hypotheses_satisfiable
  have := essentiallyEtale_inter_of_localIndEtale (P := ℚ) (K := ℚ) (L := ℚ) R hR Kt hKR hE27 hE28 hE28n hE28r hE29 hE30 hE31 hZMT
  trivial

end SatisfiableOverRationals

end Foliation.Curves.Local.Uniformization
