import Desingularization.FunctorialResolution.ProofSteps.NormalizedChartOverlaps
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

universe u

namespace Desingularization.FunctorialResolution.ProofSteps

end Desingularization.FunctorialResolution.ProofSteps

namespace Desingularization.FunctorialResolution.NormalizedBlowupOverlaps
open Desingularization.FunctorialResolution.ProofSteps

open Polynomial Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

theorem isIntegral_map_of_forall_mem_range {R S A' D' : Type*} [CommRing R] [CommRing S] [CommRing A']
    [CommRing D'] [Algebra R A'] [Algebra S D'] (φ : A' →+* D') {a : A'} (ha : IsIntegral R a)
    (hR : ∀ r : R, φ (algebraMap R A' r) ∈ (algebraMap S D').range) : IsIntegral S (φ a) := by
  obtain ⟨p, hpm, hp⟩ := ha
  have hlift : p.map (φ.comp (algebraMap R A')) ∈ lifts (algebraMap S D') := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact hR _
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift (hpm.map _)
  refine ⟨q, hqm, ?_⟩
  rw [← eval_map, hq, eval_map, ← hom_eval₂, hp, map_zero]

variable {R₀ : Type u} [CommRing R₀]

def overlapGenerators (I : Ideal R₀) (f f' : R₀) (D : Type u) [CommRing D] [Algebra R₀ D] : Set D :=
  {d | ∃ g ∈ I, d * algebraMap R₀ D f = algebraMap R₀ D g ∨ d * algebraMap R₀ D f' = algebraMap R₀ D g}

theorem mem_overlapGenerators {I : Ideal R₀} {f f' : R₀} {D : Type u} [CommRing D] [Algebra R₀ D] {d : D} :
    d ∈ overlapGenerators I f f' D ↔
      ∃ g ∈ I, d * algebraMap R₀ D f = algebraMap R₀ D g ∨ d * algebraMap R₀ D f' = algebraMap R₀ D g := by
  exact Iff.rfl

noncomputable def overlapAlgebra (I : Ideal R₀) (f f' : R₀) (D : Type u) [CommRing D] [Algebra R₀ D] :
    Subalgebra R₀ D :=
  (integralClosure (Algebra.adjoin R₀ (overlapGenerators I f f' D)) D).restrictScalars R₀

theorem overlapGenerators_comm (I : Ideal R₀) (f f' : R₀) (D : Type u) [CommRing D] [Algebra R₀ D] :
    overlapGenerators I f f' D = overlapGenerators I f' f D := by
  ext d
  simp only [mem_overlapGenerators]
  exact exists_congr fun g => and_congr_right fun _ => or_comm

theorem overlapAlgebra_comm (I : Ideal R₀) (f f' : R₀) (D : Type u) [CommRing D] [Algebra R₀ D] :
    overlapAlgebra I f f' D = overlapAlgebra I f' f D := by
  ext d
  change IsIntegral (Algebra.adjoin R₀ (overlapGenerators I f f' D)) d ↔
    IsIntegral (Algebra.adjoin R₀ (overlapGenerators I f' f D)) d
  rw [overlapGenerators_comm I f f' D]

theorem isLocalization_away_algebraMap_of_mul (f f' : R₀) (D : Type u) [CommRing D] [Algebra R₀ D] [IsLocalization.Away (f * f') D]
    [Algebra (Localization.Away f) D] [IsScalarTower R₀ (Localization.Away f) D] :
    IsLocalization.Away (algebraMap R₀ (Localization.Away f) f') D := by
  let T := Localization.Away (algebraMap R₀ (Localization.Away f) f')
  have : IsLocalization.Away (f * f') T := IsLocalization.Away.mul' (Localization.Away f) T f f'
  let e : T ≃ₐ[R₀] D := IsLocalization.algEquiv (Submonoid.powers (f * f')) T D
  have h : ∀ a : Localization.Away f, e (algebraMap (Localization.Away f) T a) =
      algebraMap (Localization.Away f) D a := by
    intro a
    have hext : (e : T →+* D).comp (algebraMap (Localization.Away f) T) =
        algebraMap (Localization.Away f) D := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      ext r
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    exact congrArg (fun g : Localization.Away f →+* D => g a) hext
  let e' : T ≃ₐ[Localization.Away f] D := { e.toRingEquiv with commutes' := h }
  exact IsLocalization.isLocalization_of_algEquiv _ e'

private theorem isIntegral_algebraMap_mul_of_mul_aeval_eq_zero {A S : Type*} [CommRing A]
    [CommRing S] [Algebra A S] {p : A[X]} (hp : p.Monic) (s : A) {r : S}
    (h : algebraMap A S s * aeval r p = 0) : IsIntegral A (algebraMap A S s * r) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h1 : (1 : S) = 0 := by
      rw [← map_one (algebraMap A S), Subsingleton.elim (1 : A) 0, map_zero]
    rw [← mul_one (algebraMap A S s * r), h1, mul_zero]
    exact isIntegral_zero
  refine ⟨(p * X).scaleRoots s, (monic_scaleRoots_iff s).mpr (hp.mul monic_X), ?_⟩
  rw [scaleRoots_eval₂_mul, hp.natDegree_mul monic_X, natDegree_X, eval₂_mul, eval₂_X, pow_succ,
    ← aeval_def, mul_assoc, ← mul_assoc (algebraMap A S s), h, zero_mul, mul_zero]

theorem nonempty_algEquiv_overlapAlgebra (I : Ideal R₀) (f f' : R₀) (hf : f ∈ I) (_hf' : f' ∈ I) (D : Type u) [CommRing D]
    [Algebra R₀ D] [IsLocalization.Away (f * f') D] [Algebra (Localization.Away f) D]
    [IsScalarTower R₀ (Localization.Away f) D] (x : normalizedBlowupChartSubalgebra I f)
    (hx : (x : Localization.Away f) = algebraMap R₀ _ f' * IsLocalization.Away.invSelf f) :
    Nonempty (Localization.Away x ≃ₐ[R₀] overlapAlgebra I f f' D) := by
  classical
  have : IsLocalization.Away (algebraMap R₀ (Localization.Away f) f') D :=
    isLocalization_away_algebraMap_of_mul f f' D
  let B := normalizedBlowupChartSubalgebra I f
  let A : Subalgebra R₀ (Localization.Away f) := Algebra.adjoin R₀
    {x | ∃ g ∈ I, x = algebraMap R₀ (Localization.Away f) g * IsLocalization.Away.invSelf f}
  have memB : ∀ b : Localization.Away f, b ∈ B ↔ IsIntegral A b := fun b => Iff.rfl
  let A' := Algebra.adjoin R₀ (overlapGenerators I f f' D)
  have memO : ∀ d : D, d ∈ overlapAlgebra I f f' D ↔ IsIntegral A' d := fun d => Iff.rfl
  let φ : Localization.Away f →ₐ[R₀] D := IsScalarTower.toAlgHom R₀ (Localization.Away f) D
  have hφ : ∀ a, φ a = algebraMap (Localization.Away f) D a := fun a => rfl
  have hφR : ∀ r : R₀, φ (algebraMap R₀ _ r) = algebraMap R₀ D r := φ.commutes
  have hunit : IsUnit (algebraMap R₀ D (f * f')) := IsLocalization.Away.algebraMap_isUnit (f * f')
  rw [map_mul] at hunit
  have hu' : IsUnit (algebraMap R₀ D f') := isUnit_of_mul_isUnit_right hunit
  obtain ⟨v, hvdef⟩ : ∃ v, φ (IsLocalization.Away.invSelf f) = v := ⟨_, rfl⟩
  have hv : algebraMap R₀ D f * v = 1 := by
    rw [← hvdef, ← hφR, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  obtain ⟨y, hydef⟩ : ∃ y, φ (x : Localization.Away f) = y := ⟨_, rfl⟩
  have hy : y = algebraMap R₀ D f' * v := by rw [← hydef, hx, map_mul, hφR, hvdef]
  obtain ⟨w, hwu'⟩ : ∃ w, w * algebraMap R₀ D f' = algebraMap R₀ D f :=
    ⟨↑hu'.unit⁻¹ * algebraMap R₀ D f, by rw [mul_right_comm, hu'.val_inv_mul, one_mul]⟩
  have hyw : y * w = 1 := by
    rw [hy, mul_comm (algebraMap R₀ D f' * v) w, ← mul_assoc, hwu', hv]
  have hxA : (x : Localization.Away f) ∈ A := Algebra.subset_adjoin ⟨f', _hf', hx⟩
  have hwA' : w ∈ A' := Algebra.subset_adjoin ⟨f, hf, Or.inr hwu'⟩
  have hAA' : ∀ a ∈ A, φ a ∈ A' := by
    intro a ha
    have hle : A.map φ ≤ A' := by
      rw [AlgHom.map_adjoin]
      apply Algebra.adjoin_mono
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨g, hg, Or.inl ?_⟩
      rw [map_mul, hφR, hvdef, mul_assoc, mul_comm v, hv, mul_one]
    exact hle (Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩)
  let T := A.map φ
  have hyT : y ∈ T := Subalgebra.mem_map.mpr ⟨_, hxA, hydef⟩
  have hTA' : ∀ t ∈ T, t ∈ A' := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp ht
    exact hAA' a ha
  have step1 : ∀ a ∈ A', ∃ N : ℕ, y ^ N * a ∈ T := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨g, hg, h | h⟩ := ha
      · refine ⟨0, Subalgebra.mem_map.mpr ⟨_, Algebra.subset_adjoin ⟨g, hg, rfl⟩, ?_⟩⟩
        rw [pow_zero, one_mul, map_mul, hφR, hvdef, ← h, mul_assoc, hv, mul_one]
      · refine ⟨1, Subalgebra.mem_map.mpr ⟨_, Algebra.subset_adjoin ⟨g, hg, rfl⟩, ?_⟩⟩
        rw [pow_one, map_mul, hφR, hvdef, ← h, hy]
        ring
    | algebraMap r =>
      exact ⟨0, by rw [pow_zero, one_mul]; exact T.algebraMap_mem r⟩
    | add a b _ _ ha hb =>
      obtain ⟨N₁, h₁⟩ := ha
      obtain ⟨N₂, h₂⟩ := hb
      refine ⟨N₁ + N₂, ?_⟩
      have e : y ^ (N₁ + N₂) * (a + b) = y ^ N₂ * (y ^ N₁ * a) + y ^ N₁ * (y ^ N₂ * b) := by ring
      rw [e]
      exact T.add_mem (T.mul_mem (T.pow_mem hyT _) h₁) (T.mul_mem (T.pow_mem hyT _) h₂)
    | mul a b _ _ ha hb =>
      obtain ⟨N₁, h₁⟩ := ha
      obtain ⟨N₂, h₂⟩ := hb
      refine ⟨N₁ + N₂, ?_⟩
      have e : y ^ (N₁ + N₂) * (a * b) = (y ^ N₁ * a) * (y ^ N₂ * b) := by ring
      rw [e]
      exact T.mul_mem h₁ h₂
  have up : ∀ (a : D) (N n : ℕ), N ≤ n → y ^ N * a ∈ T → y ^ n * a ∈ T := by
    intro a N n hNn h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNn
    have e : y ^ (N + k) * a = y ^ k * (y ^ N * a) := by ring
    rw [e]
    exact T.mul_mem (T.pow_mem hyT _) h
  have step2 : ∀ d : D, IsIntegral A' d → ∃ N : ℕ, ∃ q : A[X], q.Monic ∧
      q.eval₂ ((φ : Localization.Away f →+* D).comp (algebraMap A (Localization.Away f)))
        (y ^ N * d) = 0 := by
    intro d hd
    obtain ⟨p, hpm, hpd⟩ := hd
    have hev : ∀ᶠ n in Filter.atTop, ∀ i ∈ Finset.range (p.natDegree + 1),
        y ^ n * ((p.coeff i : A') : D) ∈ T := by
      rw [Filter.eventually_all_finset]
      intro i _
      obtain ⟨N, hN⟩ := step1 _ (p.coeff i).2
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => up _ N n hn hN⟩
    obtain ⟨N, hN⟩ := hev.exists
    have hyA' : y ∈ A' := hTA' y hyT
    let s : A' := (⟨y, hyA'⟩ : A') ^ N
    have hsD : algebraMap A' D s = y ^ N := by
      simp only [s, map_pow]
      rfl
    have hqm : (p.scaleRoots s).Monic := (monic_scaleRoots_iff s).mpr hpm
    have hqd : aeval (y ^ N * d) (p.scaleRoots s) = 0 := by
      rw [← hsD]
      exact scaleRoots_aeval_eq_zero hpd
    have hcoef : ∀ i, (((p.scaleRoots s).coeff i : A') : D) ∈ T := by
      intro i
      rw [coeff_scaleRoots]
      by_cases hi : i < p.natDegree
      · obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
        rw [hk]
        have e : ((p.coeff i * s ^ (k + 1) : A') : D) =
            y ^ (N * k) * (y ^ N * ((p.coeff i : A') : D)) := by
          simp only [s, Subalgebra.coe_mul, Subalgebra.coe_pow]
          ring
        rw [e]
        exact T.mul_mem (T.pow_mem hyT _) (hN i (Finset.mem_range.mpr (by omega)))
      · rcases (not_lt.mp hi).lt_or_eq with hi' | hi'
        · rw [coeff_eq_zero_of_natDegree_lt hi', zero_mul]
          exact T.zero_mem
        · rw [← hi', Nat.sub_self, pow_zero, mul_one, coeff_natDegree, hpm.leadingCoeff]
          exact T.one_mem
    have hlift : (p.scaleRoots s).map (algebraMap A' D) ∈
        lifts ((φ : Localization.Away f →+* D).comp (algebraMap A (Localization.Away f))) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map]
      obtain ⟨a, ha, hae⟩ := Subalgebra.mem_map.mp (hcoef n)
      exact ⟨⟨a, ha⟩, hae⟩
    obtain ⟨q, hq, -, hqm'⟩ := lifts_and_natDegree_eq_and_monic hlift (hqm.map _)
    refine ⟨N, q, hqm', ?_⟩
    rw [← eval_map, hq, eval_map]
    exact hqd
  have key : ∀ d ∈ overlapAlgebra I f f' D, ∃ n : ℕ, ∃ b : Localization.Away f,
      b ∈ B ∧ φ b = y ^ n * d := by
    intro d hd
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hk⟩ :=
      IsLocalization.surj (Submonoid.powers (algebraMap R₀ (Localization.Away f) f')) d
    have hk' : d * algebraMap R₀ D f' ^ k = φ r := by
      rw [hφ, ← hk]
      simp [IsScalarTower.algebraMap_apply R₀ (Localization.Away f) D]
    have hr₀ : φ (IsLocalization.Away.invSelf f ^ k * r) = y ^ k * d := by
      rw [map_mul, map_pow, hvdef, ← hk', hy]
      ring
    have hd' : IsIntegral A' (y ^ k * d) :=
      IsIntegral.mul (IsIntegral.pow (isIntegral_algebraMap (x := (⟨y, hTA' y hyT⟩ : A'))) _)
        ((memO d).mp hd)
    obtain ⟨N, q, hqm, hq⟩ := step2 _ hd'
    have hφr₁ : φ ((x : Localization.Away f) ^ N * (IsLocalization.Away.invSelf f ^ k * r)) =
        y ^ N * (y ^ k * d) := by
      rw [map_mul, map_pow, hydef, hr₀]
    rw [← hφr₁] at hq
    have hq0 : algebraMap (Localization.Away f) D
        (aeval ((x : Localization.Away f) ^ N * (IsLocalization.Away.invSelf f ^ k * r)) q) = 0 := by
      rw [aeval_def, hom_eval₂]
      exact hq
    obtain ⟨⟨_, j, rfl⟩, hj⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (algebraMap R₀ (Localization.Away f) f')) D _).mp hq0
    have hj' : algebraMap R₀ (Localization.Away f) f' ^ j *
        aeval ((x : Localization.Away f) ^ N * (IsLocalization.Away.invSelf f ^ k * r)) q = 0 := hj
    have hxj : algebraMap A (Localization.Away f) ((⟨x, hxA⟩ : A) ^ j) *
        aeval ((x : Localization.Away f) ^ N * (IsLocalization.Away.invSelf f ^ k * r)) q = 0 := by
      rw [map_pow]
      change (x : Localization.Away f) ^ j * _ = 0
      rw [show (x : Localization.Away f) ^ j = algebraMap R₀ (Localization.Away f) f' ^ j *
        IsLocalization.Away.invSelf f ^ j by rw [hx, mul_pow], mul_right_comm, hj', zero_mul]
    have hb := isIntegral_algebraMap_mul_of_mul_aeval_eq_zero hqm _ hxj
    refine ⟨j + N + k, _, (memB _).mpr hb, ?_⟩
    have e : algebraMap A (Localization.Away f) ((⟨x, hxA⟩ : A) ^ j) =
        (x : Localization.Away f) ^ j := by
      rw [map_pow]
      rfl
    rw [e, map_mul, map_pow, hydef, hφr₁]
    ring
  have hyU : IsUnit y := ⟨Units.mkOfMulEqOne y w hyw, rfl⟩
  have hwU : IsUnit w := ⟨Units.mkOfMulEqOne w y (by rw [mul_comm]; exact hyw), rfl⟩
  have hyu : ∀ z : Submonoid.powers x, IsUnit ((φ.comp B.val) (z : B)) := by
    rintro ⟨_, n, rfl⟩
    change IsUnit (φ ((x : Localization.Away f) ^ n))
    rw [map_pow, hydef]
    exact hyU.pow n
  let L : Localization.Away x →ₐ[R₀] D := IsLocalization.liftAlgHom hyu
  have hLalg : ∀ b : B, L (algebraMap B (Localization.Away x) b) = φ (b : Localization.Away f) := by
    intro b
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    rfl
  have hspec : ∀ (b : B) (n : ℕ),
      L (IsLocalization.mk' (Localization.Away x) b ⟨x ^ n, pow_mem (Submonoid.mem_powers x) n⟩) * y ^ n = φ b := by
    intro b n
    have h1 := congrArg L (IsLocalization.mk'_spec (Localization.Away x) b ⟨x ^ n, pow_mem (Submonoid.mem_powers x) n⟩)
    rw [map_mul, hLalg, hLalg] at h1
    rw [← h1, ← hydef, ← map_pow]
    rfl
  have hmk : ∀ (b : B) (n : ℕ),
      L (IsLocalization.mk' (Localization.Away x) b ⟨x ^ n, pow_mem (Submonoid.mem_powers x) n⟩) = φ b * w ^ n := by
    intro b n
    rw [← hspec b n, mul_assoc, ← mul_pow, hyw, one_pow, mul_one]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x) z
    dsimp only at hz ⊢
    rw [hmk] at hz
    have hb0 : algebraMap (Localization.Away f) D (b : Localization.Away f) = 0 := by
      rw [← hφ]
      exact ((hwU.pow n).mul_left_eq_zero).mp hz
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (algebraMap R₀ (Localization.Away f) f')) D _).mp hb0
    have hk' : algebraMap R₀ (Localization.Away f) f' ^ k * (b : Localization.Away f) = 0 := hk
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨x ^ k, pow_mem (Submonoid.mem_powers x) k⟩, Subtype.ext ?_⟩
    change ((x : Localization.Away f)) ^ k * (b : Localization.Away f) = 0
    rw [hx, mul_pow, mul_right_comm, hk', zero_mul]
  have hrange : L.range = overlapAlgebra I f f' D := by
    apply le_antisymm
    · intro d hd
      obtain ⟨z, rfl⟩ := (AlgHom.mem_range L).mp hd
      obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x) z
      dsimp only
      rw [hmk]
      refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
      · rw [memO]
        exact isIntegral_map_of_forall_mem_range (φ : Localization.Away f →+* D)
          ((memB _).mp b.2) (fun r => ⟨⟨_, hAA' _ r.2⟩, rfl⟩)
      · rw [memO]
        exact isIntegral_algebraMap (x := (⟨w, hwA'⟩ : A'))
    · intro d hd
      obtain ⟨n, b, hb, hbd⟩ := key d hd
      refine (AlgHom.mem_range L).mpr
        ⟨IsLocalization.mk' (Localization.Away x) (⟨b, hb⟩ : B) ⟨x ^ n, pow_mem (Submonoid.mem_powers x) n⟩, ?_⟩
      rw [hmk]
      change φ b * w ^ n = d
      rw [hbd, mul_comm (y ^ n) d, mul_assoc, ← mul_pow, hyw, one_pow, mul_one]
  exact ⟨(AlgEquiv.ofInjective L hinj).trans (Subalgebra.equivOfEq _ _ hrange)⟩

end Desingularization.FunctorialResolution.NormalizedBlowupOverlaps

namespace Desingularization.FunctorialResolution.ProofSteps

open NormalizedBlowupOverlaps

theorem normalized_charts_agree_on_overlaps : Desingularization.FunctorialResolution.ProofSteps.NormalizedChartsAgreeOnOverlaps := by
  intro R₀ _ I f f' hf hf' x x' hx hx'
  let D := Localization.Away (f * f')
  let : Algebra (Localization.Away f) D := (IsLocalization.Away.awayToAwayRight f f').toAlgebra
  let : Algebra (Localization.Away f') D := (IsLocalization.Away.awayToAwayLeft f' f).toAlgebra
  have : IsScalarTower R₀ (Localization.Away f) D :=
    IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.Away.awayToAwayRight_eq f f' r).symm
  have : IsScalarTower R₀ (Localization.Away f') D :=
    IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.Away.awayToAwayLeft_eq f' f r).symm
  have : IsLocalization.Away (f' * f) D := by
    rw [mul_comm f' f]
    infer_instance
  obtain ⟨e₁⟩ := nonempty_algEquiv_overlapAlgebra I f f' hf hf' D x hx
  obtain ⟨e₂⟩ := nonempty_algEquiv_overlapAlgebra I f' f hf' hf D x' hx'
  exact ⟨(e₁.trans (Subalgebra.equivOfEq _ _ (overlapAlgebra_comm I f f' D))).trans e₂.symm⟩

end Desingularization.FunctorialResolution.ProofSteps
