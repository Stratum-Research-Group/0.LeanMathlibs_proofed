import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoidGeneration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

section
variable {r : ℕ}

theorem exists_free_quotient_of_saturated (G : AddSubgroup (Fin r → ℤ)) (htor : ∀ n : ℕ, 0 < n → ∀ x, n • x ∈ G → x ∈ G) :
    ∃ (r' : ℕ) (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r' → Fin r → ℤ),
      Function.Surjective φ ∧ (∀ j, φ (b j) = Pi.single j 1) ∧ ∀ a, φ a = 0 ↔ a ∈ G := by
  classical
  let N : Submodule ℤ (Fin r → ℤ) := AddSubgroup.toIntSubmodule G
  have hN : ∀ x, x ∈ N ↔ x ∈ G := fun x => by rw [← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule]; rfl
  haveI : Module.IsTorsionFree ℤ ((Fin r → ℤ) ⧸ N) := Module.IsTorsionFree.of_smul_eq_zero (fun z m hzm => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hN] at hzm
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    rw [Submodule.Quotient.mk_eq_zero, hN]
    refine htor z.natAbs (Int.natAbs_pos.2 hz) x ?_
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq z with h | h
    · rw [← h]; exact hzm
    · rw [show ((z.natAbs : ℤ)) = -z by omega, neg_smul]; exact G.neg_mem hzm)
  let B := Module.finBasis ℤ ((Fin r → ℤ) ⧸ N)
  let φ : (Fin r → ℤ) →+ (Fin (Module.finrank ℤ ((Fin r → ℤ) ⧸ N)) → ℤ) :=
    (B.equivFun.toLinearMap.comp N.mkQ).toAddMonoidHom
  have hφ : ∀ a, φ a = B.equivFun (Submodule.Quotient.mk a) := fun a => rfl
  have hφ0 : ∀ a, φ a = 0 ↔ a ∈ G := fun a => by
    rw [hφ, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, hN]
  let b : Fin (Module.finrank ℤ ((Fin r → ℤ) ⧸ N)) → Fin r → ℤ := fun j =>
    (Submodule.Quotient.mk_surjective N (B j)).choose
  have hb : ∀ j, Submodule.Quotient.mk (p := N) (b j) = B j := fun j =>
    (Submodule.Quotient.mk_surjective N (B j)).choose_spec
  have hsurj : Function.Surjective φ := by
    intro v
    obtain ⟨m, hm⟩ := B.equivFun.surjective v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N m
    exact ⟨x, hm⟩
  exact ⟨_, φ, b, hsurj, fun j => by
    rw [hφ, hb]; funext i; rw [Module.Basis.equivFun_self]; simp [Pi.single_apply, eq_comm], hφ0⟩

theorem apply_sum_smul_eq_of_section {r' : ℕ} (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r' → Fin r → ℤ) (hb : ∀ j, φ (b j) = Pi.single j 1)
    (v : Fin r' → ℤ) : φ (∑ j, v j • b j) = v := by
  classical
  rw [map_sum]
  simp only [map_zsmul, hb]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

end

section
variable {G : Type*} [CommGroup G] {r : ℕ}

theorem prod_zpow_add (g : Fin r → G) (a a' : Fin r → ℤ) : ∏ i, g i ^ (a + a') i = (∏ i, g i ^ a i) * ∏ i, g i ^ a' i := by
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem prod_zpow_nsmul (g : Fin r → G) (n : ℕ) (x : Fin r → ℤ) : ∏ i, g i ^ (n • x) i = (∏ i, g i ^ x i) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, prod_zpow_add, ih, pow_succ]

theorem prod_zpow_eq_zpow_sum {ι : Type*} (u : G) (s : Finset ι) (f : ι → ℤ) : ∏ x ∈ s, u ^ f x = u ^ ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

theorem prod_prod_zpow_zpow {r' : ℕ} (g : Fin r → G) (b : Fin r' → Fin r → ℤ) (v : Fin r' → ℤ) :
    ∏ j, (∏ i, g i ^ b j i) ^ v j = ∏ i, g i ^ (∑ j, v j • b j) i := by
  simp only [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_zpow_eq_zpow_sum, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm])

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r m : ℕ}

theorem mul_mul_prod_zpow_add (g : Fin r → kˣ) (c c' : k) (a a' : Fin r → ℤ) :
    c * c' * ((∏ i, g i ^ (a + a') i : kˣ) : k) = (c * ((∏ i, g i ^ a i : kˣ) : k)) * (c' * ((∏ i, g i ^ a' i : kˣ) : k)) := by
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]; ring

theorem inv_mul_prod_zpow_neg (g : Fin r → kˣ) (c : k) (a : Fin r → ℤ) :
    c⁻¹ * ((∏ i, g i ^ (-a) i : kˣ) : k) = (c * ((∏ i, g i ^ a i : kˣ) : k))⁻¹ := by
  simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val, mul_inv]

theorem exists_pow_mul_mem_polytopeMonoid_of_valuation_lt_one {c : k} (hc : vk c < 1) (t : Fin m → Fin r → kˣ) (q : k × (Fin r → ℤ)) :
    ∃ n : ℕ, (c ^ n * q.1, q.2) ∈ polytopeMonoid vk t := by
  set M : NNReal := ∑ s, vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (add_pos_of_nonneg_of_pos zero_le zero_lt_one)) hc
  refine ⟨n, ?_⟩
  intro s
  dsimp only
  have hs : vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) ≤ M :=
    Finset.single_le_sum (f := fun s => vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k))) (fun _ _ => zero_le) (Finset.mem_univ s)
  rw [mul_assoc, map_mul, map_pow]
  calc vk c ^ n * vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k))
      ≤ (M + 1)⁻¹ * (M + 1) := mul_le_mul' hn.le (hs.trans (le_add_of_nonneg_right zero_le_one))
    _ = 1 := inv_mul_cancel₀ (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne'

theorem exists_quotient_polytopeMonoid_by_face (hM5 : FaceCutOutByVertices.{u}) [DiscretelyValuedBaseSubfield vk] (t : Fin m → Fin r → kˣ)
    (F : Set (k × (Fin r → ℤ))) (hFQ : ∀ f ∈ F, f ∈ polytopeMonoid vk t ∧ f.1 ≠ 0) (h1 : ((1 : k), (0 : Fin r → ℤ)) ∈ F)
    (hF : ∀ q ∈ polytopeMonoid vk t, ∀ q' ∈ polytopeMonoid vk t, q.1 ≠ 0 → q'.1 ≠ 0 →
      (((q.1 * q'.1, q.2 + q'.2) : k × (Fin r → ℤ)) ∈ F ↔ q ∈ F ∧ q' ∈ F)) :
    ∃ (r' m' : ℕ) (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r' → Fin r → ℤ) (t' : Fin m' → Fin r' → kˣ),
      Function.Surjective φ ∧ (∀ j, φ (b j) = Pi.single j 1) ∧
      (m' = 0 → r' = 0 ∧ ∃ c : k, vk c < 1 ∧ (c, (0 : Fin r → ℤ)) ∈ F) ∧
      (∀ q' : k × (Fin r' → ℤ), q' ∈ polytopeMonoid vk t' ↔
        ∃ f ∈ F, ((q'.1 * f.1, ∑ j, q'.2 j • b j + f.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t) ∧
      (∀ f ∈ F, φ f.2 = 0) ∧
      ∀ a, φ a = 0 → ∃ f₁ ∈ F, ∃ f₂ ∈ F, a = f₁.2 - f₂.2 := by
  classical
  by_cases hH : ∃ c : k, vk c < 1 ∧ (c, (0 : Fin r → ℤ)) ∈ F
  · obtain ⟨c, hc1, hcF⟩ := hH
    have hc0 : c ≠ 0 := (hFQ _ hcF).2
    have hpow : ∀ n : ℕ, ((c ^ n, 0) : k × (Fin r → ℤ)) ∈ F := by
      intro n
      induction n with
      | zero => simpa using h1
      | succ n ih =>
        have h2 := (hF _ (hFQ _ ih).1 _ (hFQ _ hcF).1 (hFQ _ ih).2 hc0).2 ⟨ih, hcF⟩
        simpa [pow_succ] using h2
    have hall : ∀ q ∈ polytopeMonoid vk t, q.1 ≠ 0 → q ∈ F := by
      intro q hq hq0
      obtain ⟨n, hn⟩ := exists_pow_mul_mem_polytopeMonoid_of_valuation_lt_one hc1 t (q.1⁻¹, -q.2)
      have e : ((q.1 * (c ^ n * q.1⁻¹), q.2 + -q.2) : k × (Fin r → ℤ)) = (c ^ n, 0) := by
        rw [mul_left_comm, mul_inv_cancel₀ hq0, mul_one, add_neg_cancel]
      exact ((hF q hq _ hn hq0 (mul_ne_zero (pow_ne_zero _ hc0) (inv_ne_zero hq0))).1 (by rw [e]; exact hpow n)).1
    refine ⟨0, 0, 0, fun j => j.elim0, fun s => s.elim0, fun v => ⟨0, Subsingleton.elim _ _⟩, fun j => j.elim0,
      fun _ => ⟨rfl, c, hc1, hcF⟩, ?_, fun f _ => rfl, ?_⟩
    · intro q'
      constructor
      · intro _
        obtain ⟨n, hn⟩ := exists_pow_mul_mem_polytopeMonoid_of_valuation_lt_one hc1 t (q'.1, (0 : Fin r → ℤ))
        exact ⟨(c ^ n, 0), hpow n, by simpa [mul_comm] using hn⟩
      · intro _ s
        exact s.elim0
    · intro a _
      obtain ⟨n, hn⟩ := exists_pow_mul_mem_polytopeMonoid_of_valuation_lt_one hc1 t ((1 : k), a)
      exact ⟨(c ^ n * 1, a), hall _ hn (mul_ne_zero (pow_ne_zero _ hc0) one_ne_zero), (1, 0), h1, by simp⟩
  · have hm0 : 0 < m := by
      by_contra h0
      have hm' : m = 0 := by omega
      subst hm'
      apply hH
      have hu : ∀ q : k × (Fin r → ℤ), q ∈ polytopeMonoid vk t := fun q s => s.elim0
      have hne := DiscretelyValuedBaseSubfield.ne (vk := vk)
      have e : ((DiscretelyValuedBaseSubfield.ϖ₀ vk * (DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹, 0 + 0) : k × (Fin r → ℤ)) = (1, 0) := by
        rw [mul_inv_cancel₀ hne, add_zero]
      exact ⟨DiscretelyValuedBaseSubfield.ϖ₀ vk, DiscretelyValuedBaseSubfield.lt (vk := vk),
        ((hF (DiscretelyValuedBaseSubfield.ϖ₀ vk, 0) (hu _) ((DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹, 0) (hu _) hne (inv_ne_zero hne)).1 (by rw [e]; exact h1)).1⟩
    have hface : IsPolytopeMonoidFace vk t F := by
      refine ⟨fun f hf => hFQ f hf, h1, hF, fun c hc => ?_⟩
      have h2 := (hFQ _ hc).1 ⟨0, hm0⟩
      have h3 : vk c ≤ 1 := by simpa using h2
      exact le_antisymm h3 (not_lt.1 fun hlt => hH ⟨c, hlt, hc⟩)
    obtain ⟨I, hI, ha, hb'⟩ := hM5 k vk r m t F hm0 hface
    let G : AddSubgroup (Fin r → ℤ) :=
      { carrier := {a | ∃ c : k, c ≠ 0 ∧ ∀ s ∈ I, vk (c * ((∏ i, t s i ^ a i : kˣ) : k)) = 1}
        zero_mem' := ⟨1, one_ne_zero, fun s _ => by simp⟩
        add_mem' := by
          rintro a a' ⟨c, hc, h⟩ ⟨c', hc', h'⟩
          exact ⟨c * c', mul_ne_zero hc hc', fun s hs => by rw [mul_mul_prod_zpow_add, map_mul, h s hs, h' s hs, one_mul]⟩
        neg_mem' := by
          rintro a ⟨c, hc, h⟩
          exact ⟨c⁻¹, inv_ne_zero hc, fun s hs => by rw [inv_mul_prod_zpow_neg, map_inv₀, h s hs, inv_one]⟩ }
    have hGmem : ∀ a, a ∈ G ↔ ∃ c : k, c ≠ 0 ∧ ∀ s ∈ I, vk (c * ((∏ i, t s i ^ a i : kˣ) : k)) = 1 := fun a => Iff.rfl
    have htor : ∀ n : ℕ, 0 < n → ∀ x, n • x ∈ G → x ∈ G := by
      intro n hn x hx
      obtain ⟨c, hc, h⟩ := (hGmem _).1 hx
      obtain ⟨s0, hs0⟩ := hI
      have hvc : vk c ≠ 0 := (Valuation.ne_zero_iff vk).2 hc
      have hp : ∀ s ∈ I, vk c * vk ((∏ i, t s i ^ x i : kˣ) : k) ^ n = 1 := by
        intro s hs
        have h2 := h s hs
        rw [prod_zpow_nsmul, Units.val_pow_eq_pow_val, map_mul, map_pow] at h2
        exact h2
      refine (hGmem _).2 ⟨(((∏ i, t s0 i ^ x i : kˣ) : k))⁻¹, inv_ne_zero (Units.ne_zero _), fun s hs => ?_⟩
      have h3 : vk ((∏ i, t s i ^ x i : kˣ) : k) ^ n = vk ((∏ i, t s0 i ^ x i : kˣ) : k) ^ n :=
        mul_left_cancel₀ hvc ((hp s hs).trans (hp s0 hs0).symm)
      have h4 := (pow_left_inj₀ zero_le zero_le hn.ne').1 h3
      rw [map_mul, map_inv₀, h4]
      exact inv_mul_cancel₀ ((Valuation.ne_zero_iff vk).2 (Units.ne_zero _))
    obtain ⟨r', φ, b, hsurj, hb, hker⟩ := exists_free_quotient_of_saturated G htor
    let ι : Fin I.card ≃ I := I.equivFin.symm
    refine ⟨r', I.card, φ, b, fun s j => ∏ i, t (ι s) i ^ b j i, hsurj, hb,
      fun h0 => absurd (Finset.card_eq_zero.1 h0) hI.ne_empty, ?_, ?_, ?_⟩
    · intro q'
      refine Iff.trans ?_ (hb' (q'.1, ∑ j, q'.2 j • b j))
      constructor
      · intro h s hs
        have h2 : vk (q'.1 * ((∏ j, (∏ i, t (ι (ι.symm ⟨s, hs⟩)) i ^ b j i) ^ q'.2 j : kˣ) : k)) ≤ 1 := h (ι.symm ⟨s, hs⟩)
        rw [Equiv.apply_symm_apply, prod_prod_zpow_zpow] at h2
        exact h2
      · intro h s
        show vk (q'.1 * ((∏ j, (∏ i, t (ι s) i ^ b j i) ^ q'.2 j : kˣ) : k)) ≤ 1
        rw [prod_prod_zpow_zpow]
        exact h (ι s) (ι s).2
    · intro f hf
      rw [hker]
      exact (hGmem _).2 ⟨f.1, (hFQ f hf).2, (ha f (hFQ f hf).1 (hFQ f hf).2).1 hf⟩
    · intro a h0
      obtain ⟨c, hc0, hc⟩ := (hGmem a).1 ((hker a).1 h0)
      obtain ⟨f₂, hf₂, hq⟩ := (hb' (c, a)).1 (fun s hs => (hc s hs).le)
      have hne : c * f₂.1 ≠ 0 := mul_ne_zero hc0 (hFQ f₂ hf₂).2
      have hf₁ : ((c * f₂.1, a + f₂.2) : k × (Fin r → ℤ)) ∈ F := (ha _ hq hne).2 (fun s hs => by
        show vk (c * f₂.1 * ((∏ i, t s i ^ (a + f₂.2) i : kˣ) : k)) = 1
        rw [mul_mul_prod_zpow_add, map_mul, hc s hs, (ha f₂ (hFQ f₂ hf₂).1 (hFQ f₂ hf₂).2).1 hf₂ s hs, one_mul])
      exact ⟨_, hf₁, f₂, hf₂, (add_sub_cancel_right a f₂.2).symm⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
