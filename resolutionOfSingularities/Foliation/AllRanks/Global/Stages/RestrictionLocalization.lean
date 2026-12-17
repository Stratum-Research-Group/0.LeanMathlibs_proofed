import Foliation.AllRanks.Global.Stages.RestrictionTrivialCase
import Foliation.AllRanks.Global.Stages.RootAdjoinedRingAwayDerivations
import Foliation.AllRanks.Global.Stages.RootAdjoinTransformExists

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

universe u

theorem restriction_baseChange_of_kernel_le {M M' M1 M1' : Type*} [CommRing M] [CommRing M'] [CommRing M1] [CommRing M1']
    (Δ : DerivationDatum M) (x : M) (Y : Fin Δ.rank → M) (Δ' : DerivationDatum M') (π : M →+* M')
    (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M'))
    (hD : Δ.IsLieDatum) (hres : IsRestrictionDatum Δ x Y Δ' π ρ)
    (al : M →+* M1) (al' : M' →+* M1') (φ : M1 →+* M1')
    (hφal : ∀ f, φ (al f) = al' (π f)) (hφs : Function.Surjective φ)
    (hφk : RingHom.ker φ = Ideal.span {al x})
    (D1 : Fin Δ.rank → IntDerivation M1) (D1' : Fin Δ'.rank → IntDerivation M1')
    (hc1 : Δ.CompatibleDerivations al D1) (hc1' : Δ'.CompatibleDerivations al' D1')
    (huniq : ∀ d : M1 → M1', (∀ a b, d (a + b) = d a + d b) →
      (∀ a b, d (a * b) = φ a * d b + φ b * d a) → (∀ f, d (al f) = 0) → ∀ m, d m = 0)
    (hK0 : ∀ η ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x],
      (∀ j, ∑ i, φ (η i) * al' (ρ (Pi.single i 1 - Δ.derivation i x • Y) j) = 0) →
        ∃ ζ ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], η = al x • ζ) :
    ∃ ρ1 : (Fin Δ.rank → M1) → (Fin Δ'.rank → M1'),
      IsRestrictionDatum (baseChangeDatum Δ al D1) (al x) (fun i => al (Y i)) (baseChangeDatum Δ' al' D1') φ ρ1 := by
  classical
  obtain ⟨hxR, hYx, hsurj, hker, honto, hsemi, hkerρ, hactρ, hbrkρ, hR⟩ := hres
  have hπx : π x = 0 := by rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl

  have hρsum := sum_smul_mem_and_map_sum (Δ.fieldsVanishingOn [x]) π ρ (DerivationDatum.zero_mem_G_singleton Δ x) (fun a ha b hb => DerivationDatum.add_mem_G_singleton Δ x a b ha hb)
    (fun f a ha => DerivationDatum.smul_mem_G_singleton Δ x f a ha) hsemi (ι := Fin Δ.rank)
  let ε : Fin Δ.rank → Fin Δ.rank → M := fun i => Pi.single i 1 - Δ.derivation i x • Y
  have hεG : ∀ i, ε i ∈ Δ.fieldsVanishingOn [x] := by
    intro i
    rw [DerivationDatum.mem_G_singleton_iff]
    simp only [ε, DerivationDatum.sub_act, DerivationDatum.act_single_one, DerivationDatum.smul_act, hYx, mul_one, sub_self]
  have hρε : ∀ ξ ∈ Δ.fieldsVanishingOn [x], ρ ξ = ∑ i, π (ξ i) • ρ (ε i) := by
    intro ξ hξ
    have e := DerivationDatum.eq_sum_smul_of_act_eq_zero Δ x Y ξ ((DerivationDatum.mem_G_singleton_iff Δ x ξ).1 hξ)
    conv_lhs => rw [e]
    exact (hρsum Finset.univ (fun i => ξ i) ε (fun i _ => hεG i)).2

  have hY1 : (baseChangeDatum Δ al D1).action (fun i => al (Y i)) (al x) = 1 := by
    rw [baseChangeDatum_act Δ al D1 hc1, hYx, _root_.map_one]
  have hε1 : ∀ i, (Pi.single i 1 - (baseChangeDatum Δ al D1).derivation i (al x) • (fun k => al (Y k)) :
      Fin Δ.rank → M1) = fun k => al (ε i k) := by
    intro i
    funext k
    simp only [ε, hc1 i x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, _root_.map_sub, _root_.map_mul,
      Pi.single_apply]
    split_ifs <;> simp
  have hdec1 : ∀ η ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], η = ∑ i, η i • (fun k => al (ε i k)) := by
    intro η hη
    have e := DerivationDatum.eq_sum_smul_of_act_eq_zero (baseChangeDatum Δ al D1) (al x) (fun i => al (Y i)) η
      ((DerivationDatum.mem_G_singleton_iff _ _ η).1 hη)
    simpa only [hε1] using e
  have hG1alg : ∀ ξ ∈ Δ.fieldsVanishingOn [x], (fun i => al (ξ i)) ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x] := by
    intro ξ hξ
    rw [DerivationDatum.mem_G_singleton_iff, baseChangeDatum_act Δ al D1 hc1, (DerivationDatum.mem_G_singleton_iff Δ x ξ).1 hξ, _root_.map_zero]

  let ρ1 : (Fin Δ.rank → M1) → (Fin Δ'.rank → M1') := fun η j => ∑ i, φ (η i) * al' (ρ (ε i) j)
  have hρ1 : ∀ η, ρ1 η = ∑ i, φ (η i) • (fun j => al' (ρ (ε i) j)) := by
    intro η; funext j; simp only [ρ1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hρ1lin : ∀ (f : M1) η ζ, ρ1 (f • η + ζ) = φ f • ρ1 η + ρ1 ζ := by
    intro f η ζ; funext j
    simp only [ρ1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, _root_.map_add, _root_.map_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hρ1add : ∀ η ζ, ρ1 (η + ζ) = ρ1 η + ρ1 ζ := fun η ζ => by simpa using hρ1lin 1 η ζ
  have hρ1smul : ∀ (f : M1) η, ρ1 (f • η) = φ f • ρ1 η := by
    intro f η; funext j
    simp only [ρ1, Pi.smul_apply, smul_eq_mul, _root_.map_mul, Finset.mul_sum, mul_assoc]
  have hρ1zero : ρ1 0 = 0 := by funext j; simp [ρ1]
  have hρ1sub : ∀ η ζ, ρ1 (η - ζ) = ρ1 η - ρ1 ζ := by
    intro η ζ; funext j
    simp only [ρ1, Pi.sub_apply, _root_.map_sub, sub_mul, Finset.sum_sub_distrib]
  have hρ1sum : ∀ {ι : Type} (s : Finset ι) (g : ι → M1) (v : ι → Fin Δ.rank → M1),
      ρ1 (∑ t ∈ s, g t • v t) = ∑ t ∈ s, φ (g t) • ρ1 (v t) := by
    intro ι s g v
    induction s using Finset.induction_on with
    | empty => simp [hρ1zero]
    | insert t s ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, hρ1add, hρ1smul, ih]
  have hρ1alg : ∀ ξ ∈ Δ.fieldsVanishingOn [x], ρ1 (fun i => al (ξ i)) = fun j => al' (ρ ξ j) := by
    intro ξ hξ; funext j
    rw [hρε ξ hξ]
    simp only [ρ1, hφal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, _root_.map_sum, _root_.map_mul]

  have hK : ∀ ξ ∈ Δ.fieldsVanishingOn [x], ∀ f, (baseChangeDatum Δ' al' D1').action (fun j => al' (ρ ξ j)) (φ f) =
      φ ((baseChangeDatum Δ al D1).action (fun i => al (ξ i)) f) := by
    intro ξ hξ f
    have h := huniq (fun f => (baseChangeDatum Δ' al' D1').action (fun j => al' (ρ ξ j)) (φ f) -
      φ ((baseChangeDatum Δ al D1).action (fun i => al (ξ i)) f)) ?_ ?_ ?_ f
    · exact sub_eq_zero.mp h
    · intro a b; simp only [_root_.map_add, Foliation.AllRanks.Global.Stages.derivationDatum_action_add]; ring
    · intro a b; simp only [_root_.map_mul, Foliation.AllRanks.Global.Stages.derivationDatum_action_mul, _root_.map_add]; ring
    · intro a
      simp only [hφal, baseChangeDatum_act Δ' al' D1' hc1', baseChangeDatum_act Δ al D1 hc1, hactρ ξ hξ, sub_self]
  have hL7 : ∀ η ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], ∀ f,
      (baseChangeDatum Δ' al' D1').action (ρ1 η) (φ f) = φ ((baseChangeDatum Δ al D1).action η f) := by
    intro η hη f
    have e := hdec1 η hη
    rw [hρ1 η]
    conv_rhs => rw [e]
    rw [DerivationDatum.sum_act, DerivationDatum.sum_act, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [DerivationDatum.smul_act, DerivationDatum.smul_act, _root_.map_mul, hK (ε i) (hεG i) f]

  have hbase : ∀ i j, ρ1 ((baseChangeDatum Δ al D1).bracket (fun k => al (ε i k)) (fun k => al (ε j k))) =
      (baseChangeDatum Δ' al' D1').bracket (ρ1 (fun k => al (ε i k))) (ρ1 (fun k => al (ε j k))) := by
    intro i j
    rw [baseChangeDatum_brk Δ al D1 hc1, hρ1alg _ (DerivationDatum.brk_mem_G_singleton Δ hD x _ _ (hεG i) (hεG j)), hρ1alg _ (hεG i),
      hρ1alg _ (hεG j), baseChangeDatum_brk Δ' al' D1' hc1', hbrkρ _ (hεG i) _ (hεG j)]
  have hright : ∀ a ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], ∀ z, ∀ f : M1,
      ρ1 ((baseChangeDatum Δ al D1).bracket a z) = (baseChangeDatum Δ' al' D1').bracket (ρ1 a) (ρ1 z) →
      ρ1 ((baseChangeDatum Δ al D1).bracket a (f • z)) = (baseChangeDatum Δ' al' D1').bracket (ρ1 a) (ρ1 (f • z)) := by
    intro a ha z f h
    rw [DerivationDatum.brk_smul_right, hρ1add, hρ1smul, hρ1smul, hρ1smul, h, DerivationDatum.brk_smul_right, hL7 a ha f]
  have hleft : ∀ z ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], ∀ a, ∀ f : M1,
      ρ1 ((baseChangeDatum Δ al D1).bracket a z) = (baseChangeDatum Δ' al' D1').bracket (ρ1 a) (ρ1 z) →
      ρ1 ((baseChangeDatum Δ al D1).bracket (f • a) z) = (baseChangeDatum Δ' al' D1').bracket (ρ1 (f • a)) (ρ1 z) := by
    intro z hz a f h
    rw [DerivationDatum.brk_smul_left, hρ1sub, hρ1smul, hρ1smul, hρ1smul, h, DerivationDatum.brk_smul_left, hL7 z hz f]
  have hbrk1 : ∀ η ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], ∀ ζ ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x],
      ρ1 ((baseChangeDatum Δ al D1).bracket η ζ) = (baseChangeDatum Δ' al' D1').bracket (ρ1 η) (ρ1 ζ) := by
    intro η hη ζ hζ
    have hi : ∀ i, ρ1 ((baseChangeDatum Δ al D1).bracket (fun k => al (ε i k)) ζ) =
        (baseChangeDatum Δ' al' D1').bracket (ρ1 (fun k => al (ε i k))) (ρ1 ζ) := by
      intro i
      rw [hdec1 ζ hζ]
      refine Finset.sum_induction _ (fun z => ρ1 ((baseChangeDatum Δ al D1).bracket (fun k => al (ε i k)) z) =
        (baseChangeDatum Δ' al' D1').bracket (ρ1 (fun k => al (ε i k))) (ρ1 z)) ?_ ?_ ?_
      · intro z w hz hw
        rw [DerivationDatum.brk_add_right, hρ1add, hρ1add, hz, hw, DerivationDatum.brk_add_right]
      · rw [DerivationDatum.brk_zero, hρ1zero, DerivationDatum.brk_zero]
      · intro j _
        exact hright _ (hG1alg _ (hεG i)) _ _ (hbase i j)
    rw [hdec1 η hη]
    refine Finset.sum_induction _ (fun a => ρ1 ((baseChangeDatum Δ al D1).bracket a ζ) =
      (baseChangeDatum Δ' al' D1').bracket (ρ1 a) (ρ1 ζ)) ?_ ?_ ?_
    · intro a a' ha ha'
      rw [DerivationDatum.brk_add_left, hρ1add, hρ1add, ha, ha', DerivationDatum.brk_add_left]
    · rw [DerivationDatum.zero_brk, hρ1zero, DerivationDatum.zero_brk]
    · intro i _
      exact hleft _ hζ _ _ (hi i)

  have honto1 : ∀ η' : Fin Δ'.rank → M1', ∃ η ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], ρ1 η = η' := by
    intro η'
    choose ζ hζG hζ using fun j : Fin Δ'.rank => honto (Pi.single j 1)
    choose g hg using fun j : Fin Δ'.rank => hφs (η' j)
    refine ⟨∑ j, g j • (fun i => al (ζ j i)),
      DerivationDatum.sum_smul_mem_G_singleton _ _ _ _ _ fun j _ => hG1alg _ (hζG j), ?_⟩
    rw [hρ1sum]
    funext k
    simp only [hρ1alg _ (hζG _), hζ, hg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    simp

  have hker1 : ∀ η ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x],
      ρ1 η = 0 ↔ ∃ ζ ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], η = al x • ζ := by
    intro η hη
    constructor
    · intro h0
      exact hK0 η hη (fun j => congrFun h0 j)
    · rintro ⟨ζ, -, rfl⟩
      rw [hρ1smul, hφal, hπx, _root_.map_zero, zero_smul]
  refine ⟨ρ1, Ideal.mem_map_of_mem _ hxR, hY1, hφs, hφk, honto1,
    fun η _ ζ _ f => hρ1lin f η ζ, hker1, hL7, hbrk1, ?_⟩
  show Ideal.map al' Δ'.ideal = Ideal.map φ (Ideal.map al Δ.ideal)
  rw [hR, Ideal.map_map, Ideal.map_map]
  congr 1
  exact (RingHom.ext hφal).symm

theorem isRestriction_localization {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (x : M) (Y : Fin Δ.rank → M)
    (Δ' : DerivationDatum M') (π : M →+* M') (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M'))
    (hD : Δ.IsLieDatum) (hres : IsRestrictionDatum Δ x Y Δ' π ρ) (g : M)
    (D1 : Fin Δ.rank → IntDerivation (Localization.Away g)) (D1' : Fin Δ'.rank → IntDerivation (Localization.Away (π g)))
    (hc1 : Δ.CompatibleDerivations (algebraMap M (Localization.Away g)) D1)
    (hc1' : Δ'.CompatibleDerivations (algebraMap M' (Localization.Away (π g))) D1') :
    ∃ (φ : Localization.Away g →+* Localization.Away (π g))
      (ρ1 : (Fin Δ.rank → Localization.Away g) → (Fin Δ'.rank → Localization.Away (π g))),
      (∀ f, φ (algebraMap M (Localization.Away g) f) = algebraMap M' (Localization.Away (π g)) (π f)) ∧
      IsRestrictionDatum (Δ.baseChange (algebraMap M (Localization.Away g)) D1)
        (algebraMap M (Localization.Away g) x) (fun i => algebraMap M (Localization.Away g) (Y i))
        (Δ'.baseChange (algebraMap M' (Localization.Away (π g))) D1') φ ρ1 := by
  classical
  set al := algebraMap M (Localization.Away g) with hal
  set al' := algebraMap M' (Localization.Away (π g)) with hal'
  have hgu : IsUnit ((al'.comp π) g) := IsLocalization.Away.algebraMap_isUnit (π g)
  let φ : Localization.Away g →+* Localization.Away (π g) :=
    IsLocalization.Away.lift (S := Localization.Away g) (g := al'.comp π) g hgu
  have hφal : ∀ f, φ (al f) = al' (π f) := fun f => localizationAway_lift_algebraMap g hgu f
  obtain ⟨hxR, hYx, hsurj, hker, honto, hsemi, hkerρ, hactρ, hbrkρ, hR⟩ := hres
  have hπx : π x = 0 := by rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
  have hgu' : ∀ n : ℕ, IsUnit (al' (π g) ^ n) := fun n => hgu.pow n

  have hφs : Function.Surjective φ := by
    intro z
    obtain ⟨⟨a', s'⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (π g)) z
    obtain ⟨n, hn⟩ := s'.2
    obtain ⟨a, rfl⟩ := hsurj a'
    simp only at hs
    refine ⟨IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g), ?_⟩
    have h1 := IsLocalization.mk'_spec (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)
    have h2 := congrArg φ h1
    simp only at h2
    rw [_root_.map_mul, ← hal, hφal, hφal, _root_.map_pow, _root_.map_pow] at h2
    rw [← hn, _root_.map_pow] at hs
    exact (hgu' n).mul_right_cancel (h2.trans hs.symm)

  have hφk : RingHom.ker φ = Ideal.span {al x} := by
    apply le_antisymm
    · intro t ht
      rw [RingHom.mem_ker] at ht
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers g) t
      obtain ⟨n, hn⟩ := s.2
      simp only at hs
      have h2 : al' (π a) = 0 := by rw [← hφal, ← hs, _root_.map_mul, ht, zero_mul]
      obtain ⟨⟨_, k, rfl⟩, hm0⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (π g)) (Localization.Away (π g)) (π a)).1 h2
      simp only at hm0
      have hmem : g ^ k * a ∈ Ideal.span {x} := by
        rw [← hker, RingHom.mem_ker, _root_.map_mul, _root_.map_pow]; exact hm0
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
      have hu : IsUnit (al ((s : M) * g ^ k)) := by
        rw [← hn, ← pow_add, _root_.map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow _
      have key : t * al ((s : M) * g ^ k) = al x * al c := by
        rw [_root_.map_mul, ← mul_assoc, hs, ← _root_.map_mul, mul_comm a, ← hc, _root_.map_mul, mul_comm]
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      rw [Ideal.mem_span_singleton']
      refine ⟨al c * v, ?_⟩
      calc al c * v * al x = (t * al ((s : M) * g ^ k)) * v := by rw [key]; ring
        _ = t := by rw [mul_assoc, hv, mul_one]
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, hφal, hπx, _root_.map_zero]

  have huniq : ∀ d : Localization.Away g → Localization.Away (π g), (∀ a b, d (a + b) = d a + d b) →
      (∀ a b, d (a * b) = φ a * d b + φ b * d a) → (∀ f, d (al f) = 0) → ∀ m, d m = 0 :=
    fun d _ hmul hA m => Foliation.AllRanks.Global.Stages.RootAdjoinedRingAway.leibniz_eq_zero_of_isLocalization (Submonoid.powers g) φ d hmul hA m

  have hK0 : ∀ η ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x],
      (∀ j, ∑ i, φ (η i) * al' (ρ (Pi.single i 1 - Δ.derivation i x • Y) j) = 0) →
        ∃ ζ ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], η = al x • ζ := by
    intro η hη hsum
    let ε : Fin Δ.rank → Fin Δ.rank → M := fun i => Pi.single i 1 - Δ.derivation i x • Y
    have hsum' : ∀ j, ∑ i, φ (η i) * al' (ρ (ε i) j) = 0 := hsum
    have hεG : ∀ i, ε i ∈ Δ.fieldsVanishingOn [x] := by
      intro i
      rw [DerivationDatum.mem_G_singleton_iff]
      simp only [ε, DerivationDatum.sub_act, DerivationDatum.act_single_one, DerivationDatum.smul_act, hYx, mul_one, sub_self]
    have hρsum := sum_smul_mem_and_map_sum (Δ.fieldsVanishingOn [x]) π ρ (DerivationDatum.zero_mem_G_singleton Δ x) (fun a ha b hb => DerivationDatum.add_mem_G_singleton Δ x a b ha hb)
      (fun f a ha => DerivationDatum.smul_mem_G_singleton Δ x f a ha) hsemi (ι := Fin Δ.rank)
    have hε1 : ∀ i, (Pi.single i 1 - (baseChangeDatum Δ al D1).derivation i (al x) • (fun k => al (Y k)) :
        Fin Δ.rank → Localization.Away g) = fun k => al (ε i k) := by
      intro i
      funext k
      simp only [ε, hc1 i x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, _root_.map_sub, _root_.map_mul,
        Pi.single_apply]
      split_ifs <;> simp
    have hdec1 : η = ∑ i, η i • (fun k => al (ε i k)) := by
      have e := DerivationDatum.eq_sum_smul_of_act_eq_zero (baseChangeDatum Δ al D1) (al x) (fun i => al (Y i)) η ((DerivationDatum.mem_G_singleton_iff _ _ η).1 hη)
      simpa only [hε1] using e

    obtain ⟨⟨_, n0, rfl⟩, hint⟩ :=
      IsLocalization.exist_integer_multiples (M := Submonoid.powers g) Finset.univ η
    choose c hc using fun i => hint i (Finset.mem_univ i)
    have hc' : ∀ i, al (c i) = al g ^ n0 * η i := by
      intro i
      rw [hc i, Algebra.smul_def, _root_.map_pow]

    let ξ : Fin Δ.rank → M := ∑ i, c i • ε i
    have hξG : ξ ∈ Δ.fieldsVanishingOn [x] := DerivationDatum.sum_smul_mem_G_singleton Δ x _ _ _ fun i _ => hεG i
    have h3 : (al g ^ n0) • η = fun m => al (ξ m) := by
      conv_lhs => rw [hdec1]
      funext m
      simp only [ξ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, _root_.map_sum, _root_.map_mul, hc']
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

    have h4 : ∀ j, al' (ρ ξ j) = 0 := by
      intro j
      have e1 : ρ ξ = ∑ i, π (c i) • ρ (ε i) := (hρsum Finset.univ c ε (fun i _ => hεG i)).2
      rw [e1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, _root_.map_sum, _root_.map_mul]
      have e2 : ∀ i, al' (π (c i)) = φ (al g) ^ n0 * φ (η i) := fun i => by
        rw [← hφal, hc', _root_.map_mul, _root_.map_pow]
      simp only [e2]
      calc ∑ i, φ (al g) ^ n0 * φ (η i) * al' (ρ (ε i) j)
          = φ (al g) ^ n0 * ∑ i, φ (η i) * al' (ρ (ε i) j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hsum' j, mul_zero]

    have h5 : ∀ j, ∃ m : ℕ, (π g) ^ m * ρ ξ j = 0 := by
      intro j
      obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (π g)) (Localization.Away (π g)) (ρ ξ j)).1 (h4 j)
      exact ⟨m, hm⟩
    choose m hm using h5
    have h5' : ∀ j, (π g) ^ (∑ j, m j) * ρ ξ j = 0 := by
      intro j
      have hle : m j ≤ ∑ j, m j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hm j, mul_zero]
    have hρ0 : ρ 0 = 0 := by
      have h := hsemi 0 (DerivationDatum.zero_mem_G_singleton Δ x) 0 (DerivationDatum.zero_mem_G_singleton Δ x) 1
      simpa using h
    have h6 : ρ (g ^ (∑ j, m j) • ξ) = 0 := by
      have h := hsemi ξ hξG 0 (DerivationDatum.zero_mem_G_singleton Δ x) (g ^ (∑ j, m j))
      rw [add_zero, hρ0, add_zero] at h
      rw [h]
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, _root_.map_pow, Pi.zero_apply]
      exact h5' j

    obtain ⟨z, hzG, hz⟩ := (hkerρ _ (DerivationDatum.smul_mem_G_singleton Δ x _ ξ hξG)).1 h6

    have hG1z : (fun i => al (z i)) ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x] := by
      rw [DerivationDatum.mem_G_singleton_iff, baseChangeDatum_act Δ al D1 hc1, (DerivationDatum.mem_G_singleton_iff Δ x z).1 hzG, _root_.map_zero]
    have hu : IsUnit (al g ^ (n0 + ∑ j, m j)) := (IsLocalization.Away.algebraMap_isUnit g).pow _
    obtain ⟨w, hw⟩ := hu.exists_left_inv
    refine ⟨w • (fun i => al (z i)), DerivationDatum.smul_mem_G_singleton _ _ w _ hG1z, ?_⟩
    have key : (al g ^ (n0 + ∑ j, m j)) • η = al x • (fun i => al (z i)) := by
      rw [pow_add, mul_comm, mul_smul, h3]
      funext i
      have e := congrFun hz i
      simp only [Pi.smul_apply, smul_eq_mul] at e ⊢
      rw [← _root_.map_pow, ← _root_.map_mul, e, _root_.map_mul]
    funext i
    have e := congrFun key i
    simp only [Pi.smul_apply, smul_eq_mul] at e ⊢
    calc η i = w * (al g ^ (n0 + ∑ j, m j) * η i) := by rw [← mul_assoc, hw, one_mul]
      _ = al x * (w * al (z i)) := by rw [e]; ring
  obtain ⟨ρ1, hρ1⟩ := restriction_baseChange_of_kernel_le Δ x Y Δ' π ρ hD ⟨hxR, hYx, hsurj, hker, honto, hsemi, hkerρ, hactρ,
    hbrkρ, hR⟩ al al' φ hφal hφs hφk D1 D1' hc1 hc1' huniq hK0
  exact ⟨φ, ρ1, hφal, hρ1⟩

theorem isRestriction_congrY {M M' : Type u} [CommRing M] [CommRing M'] {Δ : DerivationDatum M} {x : M}
    {Y : Fin Δ.rank → M} {Δ' : DerivationDatum M'} {π : M →+* M'} {ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M')}
    (hres : IsRestrictionDatum Δ x Y Δ' π ρ) (Y2 : Fin Δ.rank → M) (h2 : Δ.action Y2 x = 1) :
    IsRestrictionDatum Δ x Y2 Δ' π ρ :=
  ⟨hres.1, h2, hres.2.2⟩

end Foliation.AllRanks.Global.Stages

end
