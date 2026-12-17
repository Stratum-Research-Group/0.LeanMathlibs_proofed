import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.FormallyEtaleLocalizationLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.GlobalSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRingFiniteness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRingMaps
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.EtaleAwayLocalization
open MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_away_etale_of_formallyEtale_localization {A : Type u} [CommRing A] (ψa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* A) (hψ : ψa.Etale) (q : Ideal A) [q.IsPrime]
    (f a b : Fin R → A) (hb : ∀ i, b i ∉ q) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* Localization.AtPrime q)
    (hχ : χ.FormallyEtale)
    (hχX : ∀ i, χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i)) * algebraMap A _ (b i) =
      algebraMap A _ (f i) * algebraMap A _ (b i) + algebraMap A _ (a i))
    (hχT : ∀ k, χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)) = algebraMap A _ (ψa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)))) :
    ∃ t : A, t ∉ q ∧ (∀ i, b i ∣ t) ∧ ∀ (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away t B]
      (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* B),
      (∀ i, φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i)) * algebraMap A B (b i) =
        algebraMap A B (f i) * algebraMap A B (b i) + algebraMap A B (a i)) →
      (∀ k, φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)) = algebraMap A B (ψa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)))) → φ.Etale := by
  classical
  set s : A := ∏ i, b i with hs_def
  have hs : s ∉ q := fun h => by
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hb i hi
  have hbs : ∀ i, b i ∣ s := fun i => Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  let Bs := Localization.Away s
  have hsu : IsUnit (algebraMap A Bs s) := IsLocalization.Away.algebraMap_isUnit s
  have hbu : ∀ i, IsUnit (algebraMap A Bs (b i)) := fun i =>
    isUnit_of_dvd_unit (map_dvd _ (hbs i)) hsu
  let vs : Fin R → Bs := fun i => algebraMap A Bs (f i) + algebraMap A Bs (a i) * ↑(hbu i).unit⁻¹
  let φs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* Bs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap (algebraMap A Bs) ψa vs
  have hφsX : ∀ i, φs (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i)) * algebraMap A Bs (b i) =
      algebraMap A Bs (f i) * algebraMap A Bs (b i) + algebraMap A Bs (a i) := fun i => by
    simp only [φs, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap_inl, vs, add_mul, mul_assoc]
    rw [show (↑(hbu i).unit⁻¹ : Bs) * algebraMap A Bs (b i) = 1 from (hbu i).val_inv_mul, mul_one]
  have hφsT : ∀ k, φs (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)) = algebraMap A Bs (ψa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k))) := fun k =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap_inr _ _ _ k
  have hdisj : Disjoint (Submonoid.powers s : Set A) (q : Set A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hs ((inferInstance : q.IsPrime).mem_of_pow_mem n hn)
  let P := q.map (algebraMap A Bs)
  haveI hP : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) Bs q
    inferInstance hdisj
  have hcomap : P.comap (algebraMap A Bs) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s) Bs inferInstance hdisj
  let Lp := Localization.AtPrime P
  haveI hLp0 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Submonoid.powers s) Lp P
  haveI hLp : IsLocalization.AtPrime Lp q :=
    (fun (Q' : Ideal A) [Q'.IsPrime] (h : Q' = q) (H : IsLocalization.AtPrime Lp Q') => by
      subst h; exact H) _ hcomap hLp0
  let eL : Localization.AtPrime q ≃ₐ[A] Lp := IsLocalization.algEquiv q.primeCompl _ _
  have hunitLp : ∀ i, IsUnit (algebraMap A Lp (b i)) := fun i =>
    IsLocalization.map_units Lp (⟨b i, hb i⟩ : q.primeCompl)
  have heq : (algebraMap Bs Lp).comp φs = (eL : Localization.AtPrime q →+* Lp).comp χ := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRing_ringHom_eq_of_gen_eq (algebraMap A Lp) ψa f a b hunitLp _ _ (fun i => ?_) (fun i => ?_)
      (fun k => ?_) (fun k => ?_)
    · have := congrArg (algebraMap Bs Lp) (hφsX i)
      simpa only [RingHom.comp_apply, map_mul, map_add, ← IsScalarTower.algebraMap_apply] using this
    · have := congrArg eL (hχX i)
      simpa only [RingHom.comp_apply, RingHom.coe_coe, map_mul, map_add, AlgEquiv.commutes] using this
    · simp only [RingHom.comp_apply, hφsT, ← IsScalarTower.algebraMap_apply]
    · simp only [RingHom.comp_apply, hχT]
      exact eL.commutes _
  have hfeLp : @RingHom.FormallyEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) Lp _ _ ((algebraMap Bs Lp).comp φs) := by
    rw [heq]
    exact RingHom.FormallyEtale.comp (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) (S := Localization.AtPrime q) (T := Lp) hχ
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.formallyEtale_ringEquiv eL.toRingEquiv)
  have hψft : ψa.FiniteType := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.Etale.finitePresentation (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) (T := A) hψ
    exact RingHom.FiniteType.of_finitePresentation this
  have hsft : (algebraMap A Bs).FiniteType := by
    rw [RingHom.finiteType_algebraMap]
    exact IsLocalization.finiteType_of_monoid_fg (Submonoid.powers s) Bs
  have hφft : φs.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R)) ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.intLocalizationAtPrime_ringHom_ext (φs.comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R)))
      (((algebraMap A Bs).comp ψa).comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R)))]
    exact ((hsft.comp hψft).comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.finiteType_nodeRing)
  have hφfp : φs.FinitePresentation := RingHom.FinitePresentation.of_finiteType.mp hφft
  algebraize [φs]
  have hfpA : Algebra.FinitePresentation (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) Bs := hφfp
  have hetP : Algebra.IsEtaleAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) P := by
    change Algebra.FormallyEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) Lp
    rw [← RingHom.formallyEtale_algebraMap, IsScalarTower.algebraMap_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) Bs Lp]
    exact hfeLp
  have hpmem : (⟨P, hP⟩ : PrimeSpectrum Bs) ∈ Algebra.etaleLocus (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) Bs := hetP
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hpr, hr⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpmem Algebra.isOpen_etaleLocus
  obtain ⟨⟨c, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) r
  have hc : algebraMap A Bs c = IsLocalization.mk' Bs c m * algebraMap A Bs m :=
    (IsLocalization.mk'_spec Bs c m).symm
  have hbo : PrimeSpectrum.basicOpen (algebraMap A Bs c) =
      PrimeSpectrum.basicOpen (IsLocalization.mk' Bs c m) := by
    rw [hc, PrimeSpectrum.basicOpen_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.basicOpen_eq_top_of_isUnit (IsLocalization.map_units Bs m), inf_top_eq]
  have hetc : Algebra.Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) (Localization.Away (algebraMap A Bs c)) :=
    Algebra.basicOpen_subset_etaleLocus_iff_etale.mp (by rw [hbo]; exact hr)
  have hcq : c ∉ q := fun h => by
    have h1 : (⟨P, hP⟩ : PrimeSpectrum Bs) ∈ PrimeSpectrum.basicOpen (algebraMap A Bs c) := by
      rw [hbo]; exact hpr
    exact h1 (Ideal.mem_map_of_mem _ h)
  refine ⟨s * c, fun h => ?_, fun i => dvd_mul_of_dvd_left (hbs i) c, ?_⟩
  · rcases (inferInstance : q.IsPrime).mem_or_mem h with h | h
    · exact hs h
    · exact hcq h
  intro B _ _ _ φ h1 h2
  let Lc := Localization.Away (algebraMap A Bs c)
  haveI : IsLocalization.Away (s * c) Lc := IsLocalization.Away.mul' Bs Lc s c
  let eB : Lc ≃ₐ[A] B := IsLocalization.algEquiv (Submonoid.powers (s * c)) Lc B
  have hetLc : @RingHom.Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) Lc _ _ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) Lc) :=
    RingHom.etale_algebraMap.mpr hetc
  have htu : IsUnit (algebraMap A B (s * c)) := IsLocalization.Away.algebraMap_isUnit (s * c)
  have hbB : ∀ i, IsUnit (algebraMap A B (b i)) := fun i =>
    isUnit_of_dvd_unit (map_dvd _ (dvd_mul_of_dvd_left (hbs i) c)) htu
  have hcomm : ∀ x : A, eB (algebraMap Bs Lc (algebraMap A Bs x)) = algebraMap A B x := fun x => by
    rw [← IsScalarTower.algebraMap_apply A Bs Lc, AlgEquiv.commutes]
  have hLc : ∀ x, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) Lc x = algebraMap Bs Lc (φs x) := fun x =>
    IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) Bs Lc x
  have hφ : φ = (eB.toRingEquiv : Lc →+* B).comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) Lc) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRing_ringHom_eq_of_gen_eq (algebraMap A B) ψa f a b hbB _ _ h1 (fun i => ?_) h2 (fun k => ?_)
    · have := congrArg (fun x => eB (algebraMap Bs Lc x)) (hφsX i)
      simp only [map_mul, map_add, hcomm] at this
      simp only [RingHom.comp_apply, RingHom.coe_coe, hLc]
      exact this
    · simp only [RingHom.comp_apply, hLc, hφsT]
      exact hcomm _
  rw [hφ]
  exact RingHom.Etale.respectsIso.1 (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) (S := Lc) (T := B) _ eB.toRingEquiv hetLc

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.EtaleAwayLocalization
