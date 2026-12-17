import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.EtaleFrobeniusLift
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusPowerLifts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.JetsUnderEtaleNeighborhoods
import Desingularization.FunctorialResolution.ProofSteps.JetNeighborhoodsAndCharts
namespace Desingularization.FunctorialResolution.KaehlerRank.EtaleSetupsFromJetSplitting
universe u

section

open scoped TensorProduct

section

lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.map_mem_of_tensor_equiv {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB]
    [Algebra B KB] [Algebra A B] (φ : K →+* KB) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB)
    (Φ : TensorProduct A B Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra)
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φ x))
    (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) : φ x ∈ QB.piece ν := by
  have h := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coeff_mem_gradedPiece QB (Φ (1 ⊗ₜ Q.generator hx)).2 ν
  rwa [hΦ, map_one, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h

lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.exists_lift_of_away (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
    (IS : Ideal A) (ρ : A ⧸ IS →ₐ[k] A) (hρ : ∀ x, Ideal.Quotient.mk IS (ρ x) = x) (g' : A)
    [IsLocalization.Away g' B] (hu : IsUnit (algebraMap A B (ρ (Ideal.Quotient.mk IS g'))))
    (IB : Ideal B) [IB.IsPrime] (hIB : IB = IS.map (algebraMap A B)) (e m : ℕ) (hm : m ≤ p ^ e)
    (κ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k IB (p ^ e) →ₐ[k] B ⧸ IB ^ m)
    (hκ : ∀ x, κ ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k IB (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) :
    ∃ σ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k IB (p ^ e) →ₐ[k] B, ∀ c, Ideal.Quotient.mk (IB ^ m) (σ c) = κ c := by
  let ρ₀ : A →+* B := (algebraMap A B).comp (ρ.toRingHom.comp (Ideal.Quotient.mk IS))
  have hu' : IsUnit (ρ₀ g') := hu
  let ρB : B →+* B := IsLocalization.Away.lift g' hu'
  have hρA : ∀ a : A, ρB (algebraMap A B a) = algebraMap A B (ρ (Ideal.Quotient.mk IS a)) :=
    IsLocalization.Away.lift_eq _ hu'
  have hρk : ∀ c : k, ρB (algebraMap k B c) = algebraMap k B c := by
    intro c
    rw [IsScalarTower.algebraMap_apply k A B, hρA, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]
  have hρI : ∀ x ∈ IB, ρB x = 0 := by
    intro x hx
    rw [hIB] at hx
    have : IS.map (algebraMap A B) ≤ RingHom.ker ρB := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, hρA, (Ideal.Quotient.eq_zero_iff_mem).mpr ha, map_zero, map_zero]
    exact this hx
  have hρ' : ∀ x, ρB x - x ∈ IB := by
    have : (Ideal.Quotient.mk IB).comp ρB = Ideal.Quotient.mk IB := by
      apply IsLocalization.ringHom_ext (Submonoid.powers g')
      ext a
      simp only [RingHom.comp_apply]
      rw [hρA, Ideal.Quotient.eq, ← map_sub, hIB]
      apply Ideal.mem_map_of_mem
      rw [← Ideal.Quotient.eq, hρ]
    intro x
    rw [← Ideal.Quotient.eq]
    exact RingHom.congr_fun this x
  exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.exists_powerSubring_section_lift p IB e m hm ρB hρk hρI hρ' κ hκ

lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.etale_aeval_of_away (k : Type u) [Field k] {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra A B]
    [Algebra k B] [IsScalarTower k A B] (IS : Ideal A) [IS.IsPrime] (g' : A) [IsLocalization.Away g' B]
    (hg' : g' ∉ IS) (IB : Ideal B) (hIB : IB = IS.map (algebraMap A B)) {d : ℕ} (t : Fin d → A)
    (hEt : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk IS (t i)) :
      MvPolynomial (Fin d) k →ₐ[k] A ⧸ IS).toRingHom.Etale) :
    (MvPolynomial.aeval (fun i => Ideal.Quotient.mk IB (algebraMap A B (t i))) :
      MvPolynomial (Fin d) k →ₐ[k] B ⧸ IB).toRingHom.Etale := by
  have hf2 := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.quotientMap_localizationAway_etale g' IS hg' IB hIB
  have hcomp := RingHom.Etale.stableUnderComposition _ _ hEt hf2
  convert hcomp using 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, RingHom.comp_apply]
    rw [← Ideal.Quotient.mk_algebraMap k IS c, Ideal.quotientMap_mk, ← IsScalarTower.algebraMap_apply k A B,
      Ideal.Quotient.mk_algebraMap]
  · intro i
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, RingHom.comp_apply]
    rw [Ideal.quotientMap_mk]

end

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_jet_fields_of_split_jet (hJS : _root_.Desingularization.FunctorialResolution.GoodSetups.JetsSplitByWeight.{u}) : _root_.Desingularization.FunctorialResolution.GoodSetups.JetFieldsExistAfterBaseChange.{u} := by
  intro k _ _ p _ _ A K _ _ _ _ _ Q hprime hfg ρ hρ d t hEt ι N hsplit e m hm1 hm n₁ hP
  haveI := hprime
  refine (hJS k p A K Q e m n₁ hprime hfg hm N hsplit).elim fun g₀ hg => ?_
  have hg₀ : g₀ ∉ Q.baseIdeal := hg.1
  have hJA := hg.2
  have hh0 : Ideal.Quotient.mk Q.baseIdeal g₀ ≠ 0 := fun h => hg₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  haveI : IsDomain (A ⧸ Q.baseIdeal) := Ideal.Quotient.isDomain Q.baseIdeal
  have hμg' : Ideal.Quotient.mk Q.baseIdeal (g₀ * ρ (Ideal.Quotient.mk Q.baseIdeal g₀)) =
      Ideal.Quotient.mk Q.baseIdeal g₀ * Ideal.Quotient.mk Q.baseIdeal g₀ := by rw [map_mul, hρ]
  have hg'IS : g₀ * ρ (Ideal.Quotient.mk Q.baseIdeal g₀) ∉ Q.baseIdeal := by
    intro h
    have h2 := (Ideal.Quotient.eq_zero_iff_mem).mpr h
    rw [hμg'] at h2
    exact mul_ne_zero hh0 hh0 h2
  refine ⟨g₀ * ρ (Ideal.Quotient.mk Q.baseIdeal g₀), hg'IS, ?_⟩
  intro B KB _ _ _ _ _ _ _ φ QB hBC
  have hφA : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B) := hBC.1
  have hQBIS : QB.baseIdeal = Q.baseIdeal.map (algebraMap A B) := hBC.2.1
  refine hBC.2.2.elim fun Φ hΦ => ?_
  have hMB : ∀ ν x, x ∈ Q.piece ν → φ x ∈ QB.piece ν := fun ν x hx => _root_.Desingularization.FunctorialResolution.KaehlerRank.map_mem_of_tensor_equiv φ Q QB Φ hΦ ν x hx
  have hg'u : IsUnit (algebraMap A B (g₀ * ρ (Ideal.Quotient.mk Q.baseIdeal g₀))) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hg₀u : IsUnit (algebraMap A B g₀) := isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact hg'u)
  have hrhu : IsUnit (algebraMap A B (ρ (Ideal.Quotient.mk Q.baseIdeal g₀))) :=
    isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact hg'u)
  have hdisjB : Disjoint (Submonoid.powers (g₀ * ρ (Ideal.Quotient.mk Q.baseIdeal g₀)) : Set A) Q.baseIdeal := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hg'IS (hprime.mem_of_pow_mem n hn)
  haveI hQBprime : QB.baseIdeal.IsPrime := by
    rw [hQBIS]
    exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers _) B _ hprime hdisjB
  letI : Algebra (Localization.Away g₀) (Localization.Away (algebraMap A K g₀)) :=
    (Localization.awayMap (algebraMap A K) g₀).toAlgebra
  have haway : ∀ a : A, algebraMap (Localization.Away g₀) (Localization.Away (algebraMap A K g₀))
      (algebraMap A (Localization.Away g₀) a) =
        algebraMap K (Localization.Away (algebraMap A K g₀)) (algebraMap A K a) := by
    intro a
    show Localization.awayMap (algebraMap A K) g₀ (algebraMap A (Localization.Away g₀) a) = _
    simp [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  have hι : ∀ (a : A) (z : K), algebraMap K (Localization.Away (algebraMap A K g₀)) (a • z) =
      algebraMap A (Localization.Away g₀) a • algebraMap K (Localization.Away (algebraMap A K g₀)) z := by
    intro a z
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, haway]
  let Q₀ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData (Localization.Away g₀) (Localization.Away (algebraMap A K g₀)) :=
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.baseChangeBySpan (algebraMap K (Localization.Away (algebraMap A K g₀))) Q
  have hdisj₀ : Disjoint (Submonoid.powers g₀ : Set A) Q.baseIdeal := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hg₀ (hprime.mem_of_pow_mem n hn)
  haveI hQ₀prime : Q₀.baseIdeal.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g₀) (Localization.Away g₀) Q.baseIdeal hprime hdisj₀
  refine (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_frobenius_power_lift k p (Localization.Away g₀) Q₀.baseIdeal e m hQ₀prime.isRadical hm).elim fun κ₀ hκ₀ => ?_
  refine (hJA Q₀ rfl (fun ν => rfl) κ₀ hκ₀).elim fun J hJ => ?_
  refine hJ.elim fun w₀ hJ => ?_
  refine hJ.elim fun wt hJ => ?_
  have hJn : J.degreeBound = n₁ := hJ.1
  have hJjet := hJ.2.1
  have hadapt := hJ.2.2
  letI : Algebra (Localization.Away g₀) B := (IsLocalization.Away.lift g₀ hg₀u).toAlgebra
  have hB₀B : ∀ a : A, algebraMap (Localization.Away g₀) B (algebraMap A (Localization.Away g₀) a) =
      algebraMap A B a := IsLocalization.Away.lift_eq g₀ hg₀u
  have hB₀Bc : (algebraMap (Localization.Away g₀) B).comp (algebraMap A (Localization.Away g₀)) =
      algebraMap A B := RingHom.ext hB₀B
  have hφu : IsUnit (φ (algebraMap A K g₀)) := by
    rw [← RingHom.comp_apply, hφA, RingHom.comp_apply]; exact hg₀u.map _
  let φ₀K : Localization.Away (algebraMap A K g₀) →+* KB := IsLocalization.Away.lift (algebraMap A K g₀) hφu
  have hφ₀ι : ∀ z, φ₀K (algebraMap K _ z) = φ z := IsLocalization.Away.lift_eq _ hφu
  have hφ₀K : φ₀K.comp (algebraMap (Localization.Away g₀) (Localization.Away (algebraMap A K g₀))) =
      (algebraMap B KB).comp (algebraMap (Localization.Away g₀) B) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g₀)
    ext a
    simp only [RingHom.comp_apply]
    rw [haway, hφ₀ι, hB₀B, ← RingHom.comp_apply φ, hφA, RingHom.comp_apply]
  have hIS₀B : Q₀.baseIdeal.map (algebraMap (Localization.Away g₀) B) = QB.baseIdeal := by
    show (Q.baseIdeal.map (algebraMap A (Localization.Away g₀))).map (algebraMap (Localization.Away g₀) B) = QB.baseIdeal
    rw [Ideal.map_map, hB₀Bc, hQBIS]
  have hnil : IsNilpotent (Ideal.Quotient.mk (Q₀.baseIdeal ^ m)
      (algebraMap A (Localization.Away g₀) (ρ (Ideal.Quotient.mk Q.baseIdeal g₀) - g₀))) := by
    refine ⟨m, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.pow_mem_pow
    apply Ideal.mem_map_of_mem
    rw [← Ideal.Quotient.eq, hρ]
  have hθu : IsUnit (((Ideal.Quotient.mk (Q₀.baseIdeal ^ m)).comp (algebraMap A (Localization.Away g₀)))
      (g₀ * ρ (Ideal.Quotient.mk Q.baseIdeal g₀))) := by
    simp only [RingHom.comp_apply, map_mul]
    have hu0 : IsUnit (Ideal.Quotient.mk (Q₀.baseIdeal ^ m) (algebraMap A (Localization.Away g₀) g₀)) :=
      (IsLocalization.Away.algebraMap_isUnit g₀).map _
    refine hu0.mul ?_
    have e : Ideal.Quotient.mk (Q₀.baseIdeal ^ m) (algebraMap A (Localization.Away g₀) (ρ (Ideal.Quotient.mk Q.baseIdeal g₀))) =
        Ideal.Quotient.mk (Q₀.baseIdeal ^ m) (algebraMap A (Localization.Away g₀) g₀) +
          Ideal.Quotient.mk (Q₀.baseIdeal ^ m) (algebraMap A (Localization.Away g₀) (ρ (Ideal.Quotient.mk Q.baseIdeal g₀) - g₀)) := by
      rw [← map_add, ← map_add, add_sub_cancel]
    rw [e]
    exact hnil.isUnit_add_left_of_commute hu0 (Commute.all _ _)
  let θ : B →+* Localization.Away g₀ ⧸ Q₀.baseIdeal ^ m :=
    IsLocalization.Away.lift (g₀ * ρ (Ideal.Quotient.mk Q.baseIdeal g₀)) hθu
  have hθA : ∀ a : A, θ (algebraMap A B a) = Ideal.Quotient.mk _ (algebraMap A (Localization.Away g₀) a) :=
    IsLocalization.Away.lift_eq _ hθu
  have hθ2 : ∀ x, θ (algebraMap (Localization.Away g₀) B x) = Ideal.Quotient.mk _ x := by
    have : θ.comp (algebraMap (Localization.Away g₀) B) = Ideal.Quotient.mk _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers g₀)
      ext a
      simp only [RingHom.comp_apply]
      rw [hB₀B, hθA]
    exact fun x => RingHom.congr_fun this x
  have hleIS : Q₀.baseIdeal ≤ QB.baseIdeal.comap (algebraMap (Localization.Away g₀) B) :=
    Ideal.map_le_iff_le_comap.mp (le_of_eq hIS₀B)
  have hlem : Q₀.baseIdeal ^ m ≤ (QB.baseIdeal ^ m).comap (algebraMap (Localization.Away g₀) B) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hIS₀B]
  let φbar : Localization.Away g₀ ⧸ Q₀.baseIdeal ^ m →+* B ⧸ QB.baseIdeal ^ m :=
    Ideal.quotientMap (QB.baseIdeal ^ m) (algebraMap (Localization.Away g₀) B) hlem
  have hθ3 : ∀ b, φbar (θ b) = Ideal.Quotient.mk _ b := by
    have : φbar.comp θ = Ideal.Quotient.mk _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (g₀ * ρ (Ideal.Quotient.mk Q.baseIdeal g₀)))
      ext a
      simp only [RingHom.comp_apply]
      rw [hθA, Ideal.quotientMap_mk, hB₀B]
    exact fun b => RingHom.congr_fun this b
  have hsurj : ∀ b, b - algebraMap (Localization.Away g₀) B (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (θ b)) ∈ QB.baseIdeal ^ m := by
    intro b
    rw [← Ideal.Quotient.eq, ← hθ3 b]
    conv_lhs => rw [← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.quotient_mk_lift (Q₀.baseIdeal ^ m) (θ b)]
    exact Ideal.quotientMap_mk
  have hθIS : QB.baseIdeal.map θ ≤ Q₀.baseIdeal.map (Ideal.Quotient.mk (Q₀.baseIdeal ^ m)) := by
    rw [hQBIS, Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.comp_apply, hθA]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)
  have hθ0 : ∀ a ∈ QB.baseIdeal ^ m, θ a = 0 := by
    intro a ha
    have h1 : θ a ∈ (QB.baseIdeal ^ m).map θ := Ideal.mem_map_of_mem θ ha
    rw [Ideal.map_pow] at h1
    have h2 := Ideal.pow_right_mono hθIS m h1
    rw [← Ideal.map_pow, Ideal.map_quotient_self] at h2
    exact (Submodule.mem_bot _).mp h2
  have hM₀ : ∀ ν, ∀ x ∈ Q₀.piece ν, φ₀K x ∈ QB.piece ν := by
    intro ν x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hφ₀ι]; exact hMB ν y hy
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul b x _ hx => rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.fractionMap_smul φ₀K hφ₀K]; exact Submodule.smul_mem _ _ hx
  have hspanA : ∀ ν, ∀ x' ∈ QB.piece ν, ∃ x ∈ Q₀.piece ν, x' - φ₀K x ∈ QB.baseIdeal ^ m • QB.piece ν := by
    intro ν x' hx'
    have hsp := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.mem_span_image_of_mem φ Q QB Φ hΦ hx'
    have hle : Submodule.span B (φ '' Q.piece ν) ≤ QB.piece ν :=
      Submodule.span_le.2 (by rintro _ ⟨y, hy, rfl⟩; exact hMB ν y hy)
    induction hsp using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨_, Submodule.subset_span ⟨y, hy, rfl⟩, by rw [hφ₀ι, sub_self]; exact zero_mem _⟩
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩
    | add a b ha hb pa pb =>
      obtain ⟨x1, hx1, e1⟩ := pa (hle ha)
      obtain ⟨x2, hx2, e2⟩ := pb (hle hb)
      refine ⟨x1 + x2, add_mem hx1 hx2, ?_⟩
      rw [map_add, add_sub_add_comm]; exact add_mem e1 e2
    | smul b a ha pa =>
      obtain ⟨x1, hx1, e1⟩ := pa (hle ha)
      refine ⟨_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (θ b) • x1, Submodule.smul_mem _ _ hx1, ?_⟩
      have e : b • a - φ₀K (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (θ b) • x1) =
          (b - algebraMap (Localization.Away g₀) B (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (θ b))) • a +
            algebraMap (Localization.Away g₀) B (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (θ b)) • (a - φ₀K x1) := by
        rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.fractionMap_smul φ₀K hφ₀K, sub_smul, smul_sub]; abel
      rw [e]
      exact add_mem (Submodule.smul_mem_smul (hsurj b) (hle ha)) (Submodule.smul_mem _ _ e1)
  have hinj : ∀ ν, ∀ x ∈ Q₀.piece ν, φ₀K x ∈ QB.baseIdeal ^ m • QB.piece ν → x ∈ Q₀.baseIdeal ^ m • Q₀.piece ν := by
    intro ν x hx hxm
    obtain ⟨n, y, hy, hxy⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.exists_pow_smul_eq_of_mem_span_image g₀
      (algebraMap K (Localization.Away (algebraMap A K g₀))) hι (Q.piece ν) hx
    have h1 : φ y ∈ QB.baseIdeal ^ m • QB.piece ν := by
      rw [← hφ₀ι, ← hxy, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.fractionMap_smul φ₀K hφ₀K]; exact Submodule.smul_mem _ _ hxm
    have h2 := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.map_mem_pow_smul_span_of_mem φ Q QB Φ hΦ
      (algebraMap K (Localization.Away (algebraMap A K g₀))) hι Q₀.baseIdeal m θ hθ0 hθA ν y hy h1
    have hx' : x = IsLocalization.mk' (Localization.Away g₀) (1 : A) (⟨g₀ ^ n, n, rfl⟩ : Submonoid.powers g₀) •
        (algebraMap A (Localization.Away g₀) (g₀ ^ n) • x) := by
      rw [smul_smul, IsLocalization.mk'_spec, map_one, one_smul]
    rw [hx', hxy]
    exact Submodule.smul_mem _ _ h2
  let β0 : Localization.Away g₀ ⧸ Q₀.baseIdeal →+* B ⧸ QB.baseIdeal :=
    Ideal.quotientMap QB.baseIdeal (algebraMap (Localization.Away g₀) B) hleIS
  have hβinj : Function.Injective β0 := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    have h1 : θ (algebraMap (Localization.Away g₀) B x) ∈ Q₀.baseIdeal.map (Ideal.Quotient.mk (Q₀.baseIdeal ^ m)) :=
      hθIS (Ideal.mem_map_of_mem θ hz)
    rw [hθ2, Ideal.mem_quotient_iff_mem (Ideal.pow_le_self (by omega))] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h1
  have hβsurj : Function.Surjective β0 := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (θ b)), ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    have := Ideal.pow_le_self (I := QB.baseIdeal) (show m ≠ 0 by omega) (hsurj b)
    rw [← neg_sub]; exact neg_mem this
  let β : Localization.Away g₀ ⧸ Q₀.baseIdeal ≃+* B ⧸ QB.baseIdeal := RingEquiv.ofBijective β0 ⟨hβinj, hβsurj⟩
  let ψ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.powerSubringEquiv (k := k) p Q₀.baseIdeal QB.baseIdeal e β
  refine (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_frobenius_power_lift k p B QB.baseIdeal e m hQBprime.isRadical hm).elim fun κB hκB => ?_
  have hκ : ∀ c, κB (ψ c) = Ideal.Quotient.mk _ (algebraMap (Localization.Away g₀) B (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ₀ c))) := by
    intro c
    obtain ⟨x, hx⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_eq_pow_of_mem_frobeniusImage k p Q₀.baseIdeal e c c.2
    have hc : c = ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k Q₀.baseIdeal (p ^ e) x⟩ := Subtype.ext hx
    have hψc : ψ c = ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) (algebraMap (Localization.Away g₀) B x)⟩ := by
      apply Subtype.ext
      rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.coe_powerSubringEquiv_apply, hx]
      show β0 ((Ideal.Quotient.mk Q₀.baseIdeal x) ^ (p ^ e)) =
        (Ideal.Quotient.mk QB.baseIdeal (algebraMap (Localization.Away g₀) B x)) ^ (p ^ e)
      rw [map_pow, Ideal.quotientMap_mk]
    rw [hψc, hκB, hc, hκ₀, Ideal.Quotient.eq, ← map_pow, ← map_sub]
    exact hlem (by rw [← Ideal.Quotient.eq, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.quotient_mk_lift])
  have hjet := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.isJetOf_transport φ₀K hφ₀K Q₀ QB hIS₀B.le (p ^ e) m κ₀ κB ψ hκ hM₀ hspanA hinj J w₀ hJjet
  have hρu : IsUnit (algebraMap A B (ρ (Ideal.Quotient.mk Q.baseIdeal (g₀ * ρ (Ideal.Quotient.mk Q.baseIdeal g₀))))) := by
    rw [hμg', map_mul, map_mul]; exact hrhu.mul hrhu
  refine (_root_.Desingularization.FunctorialResolution.KaehlerRank.exists_lift_of_away k p Q.baseIdeal ρ hρ (g₀ * ρ (Ideal.Quotient.mk Q.baseIdeal g₀)) hρu QB.baseIdeal hQBIS e m hm κB hκB).elim
    fun σV hσV => ?_
  have hEtB := _root_.Desingularization.FunctorialResolution.KaehlerRank.etale_aeval_of_away k Q.baseIdeal (g₀ * ρ (Ideal.Quotient.mk Q.baseIdeal g₀)) hg'IS QB.baseIdeal hQBIS t hEt
  refine ⟨J.map ψ.toRingHom, κB, fun i => φ₀K (w₀ i), wt, σV,
    fun i => ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) (algebraMap A B (t i))⟩, hJn, ⟨hjet, ?_, hκB, hσV,
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.etale_aeval_frobeniusPowerSubalgebra k p B QB.baseIdeal d (fun i => algebraMap A B (t i)) e hEtB, hEtB, fun i => rfl⟩, ?_⟩
  · rw [show (J.map ψ.toRingHom).degreeBound = n₁ from hJn]
    exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.presented_of_map φ Q QB Φ hΦ hφA hMB n₁ hP
  · intro i
    refine (hadapt i).elim fun x hx => ⟨x, hx.1, ?_⟩
    exact (congrArg φ₀K hx.2).trans (hφ₀ι x)

end

end Desingularization.FunctorialResolution.KaehlerRank.EtaleSetupsFromJetSplitting
