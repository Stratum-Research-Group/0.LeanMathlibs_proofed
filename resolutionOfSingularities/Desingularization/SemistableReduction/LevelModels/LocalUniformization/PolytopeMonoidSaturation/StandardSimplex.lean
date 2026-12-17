import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.FaceCutOutByVertices

noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal}

def standardSimplexVertex (ϖ : kˣ) (r : ℕ) : Fin (r + 1) → Fin r → kˣ := fun s i => if s = i.succ then ϖ else 1

def vertexExponent {r : ℕ} (s : Fin (r + 1)) : (Fin r → ℤ) →+ ℤ where
  toFun a := (Fin.cons 0 a : Fin (r + 1) → ℤ) s
  map_zero' := by refine Fin.cases ?_ (fun i => ?_) s <;> simp
  map_add' a a' := by refine Fin.cases ?_ (fun i => ?_) s <;> simp

theorem vertexExponent_zero {r : ℕ} (a : Fin r → ℤ) : vertexExponent 0 a = 0 := rfl
theorem vertexExponent_succ {r : ℕ} (i : Fin r) (a : Fin r → ℤ) : vertexExponent i.succ a = a i := rfl

theorem prod_standardSimplexVertex_zpow (ϖ : kˣ) (r : ℕ) (s : Fin (r + 1)) (a : Fin r → ℤ) : ∏ i, standardSimplexVertex ϖ r s i ^ a i = ϖ ^ vertexExponent s a := by
  refine Fin.cases ?_ (fun j => ?_) s
  · rw [vertexExponent_zero, zpow_zero]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [standardSimplexVertex, if_neg (Fin.succ_ne_zero i).symm, one_zpow]
  · rw [vertexExponent_succ, Finset.prod_eq_single j]
    · rw [standardSimplexVertex, if_pos rfl]
    · intro i _ hij
      rw [standardSimplexVertex, if_neg (fun h => hij (Fin.succ_inj.1 h).symm), one_zpow]
    · intro h; exact absurd (Finset.mem_univ j) h

theorem valuation_mul_prod_standardSimplexVertex_zpow (ϖ : kˣ) (r : ℕ) (s : Fin (r + 1)) (c : k) (a : Fin r → ℤ) :
    vk (c * ((∏ i, standardSimplexVertex ϖ r s i ^ a i : kˣ) : k)) = vk c * vk (ϖ : k) ^ vertexExponent s a := by
  rw [prod_standardSimplexVertex_zpow, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀]

theorem mem_polytopeMonoid_standardSimplexVertex_iff (ϖ : kˣ) (r : ℕ) (q : k × (Fin r → ℤ)) :
    q ∈ polytopeMonoid vk (standardSimplexVertex ϖ r) ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * (ϖ : k) ^ q.2 i) ≤ 1 := by
  constructor
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · have h0 : vk (q.1 * ((∏ i, standardSimplexVertex ϖ r 0 i ^ q.2 i : kˣ) : k)) ≤ 1 := h 0
      rwa [valuation_mul_prod_standardSimplexVertex_zpow, vertexExponent_zero, zpow_zero, mul_one] at h0
    · have h1 : vk (q.1 * ((∏ i, standardSimplexVertex ϖ r j.succ i ^ q.2 i : kˣ) : k)) ≤ 1 := h j.succ
      rw [valuation_mul_prod_standardSimplexVertex_zpow, vertexExponent_succ] at h1
      rwa [map_mul, map_zpow₀]
  · rintro ⟨h0, h1⟩ s
    show vk (q.1 * ((∏ i, standardSimplexVertex ϖ r s i ^ q.2 i : kˣ) : k)) ≤ 1
    rw [valuation_mul_prod_standardSimplexVertex_zpow]
    refine Fin.cases ?_ (fun i => ?_) s
    · rwa [vertexExponent_zero, zpow_zero, mul_one]
    · have h2 := h1 i
      rw [map_mul, map_zpow₀] at h2
      rwa [vertexExponent_succ]

theorem exists_quotient_standardSimplex_by_face [DiscretelyValuedBaseSubfield vk] (ϖ : kˣ) (hϖ : vk (ϖ : k) < 1) (r : ℕ)
    (F : Set (k × (Fin r → ℤ))) (hFQ : ∀ f ∈ F, f ∈ polytopeMonoid vk (standardSimplexVertex ϖ r) ∧ f.1 ≠ 0) (h1 : ((1 : k), (0 : Fin r → ℤ)) ∈ F)
    (hF : ∀ q ∈ polytopeMonoid vk (standardSimplexVertex ϖ r), ∀ q' ∈ polytopeMonoid vk (standardSimplexVertex ϖ r), q.1 ≠ 0 → q'.1 ≠ 0 →
      (((q.1 * q'.1, q.2 + q'.2) : k × (Fin r → ℤ)) ∈ F ↔ q ∈ F ∧ q' ∈ F))
    (hV : ¬ ∃ c : k, vk c < 1 ∧ (c, (0 : Fin r → ℤ)) ∈ F) :
    ∃ (r' : ℕ) (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r' → Fin r → ℤ),
      Function.Surjective φ ∧ (∀ j, φ (b j) = Pi.single j 1) ∧
      (∀ q' : k × (Fin r' → ℤ), q' ∈ polytopeMonoid vk (standardSimplexVertex ϖ r') ↔
        ∃ f ∈ F, ((q'.1 * f.1, ∑ j, q'.2 j • b j + f.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk (standardSimplexVertex ϖ r)) ∧
      (∀ f ∈ F, φ f.2 = 0) ∧
      ∀ a, φ a = 0 → ∃ f₁ ∈ F, ∃ f₂ ∈ F, a = f₁.2 - f₂.2 := by
  classical
  have hface : IsPolytopeMonoidFace vk (standardSimplexVertex ϖ r) F := by
    refine ⟨fun f hf => hFQ f hf, h1, hF, fun c hc => ?_⟩
    have h3 : vk c ≤ 1 := ((mem_polytopeMonoid_standardSimplexVertex_iff ϖ r _).1 (hFQ _ hc).1).1
    exact le_antisymm h3 (not_lt.1 fun hlt => hV ⟨c, hlt, hc⟩)
  obtain ⟨I, hI, ha, hb'⟩ := face_cut_out_by_vertices k vk r (r + 1) (standardSimplexVertex ϖ r) F (Nat.succ_pos r) hface
  obtain ⟨j0, hj0, hj00⟩ : ∃ j0 ∈ I, ((0 : Fin (r + 1)) ∈ I → j0 = 0) := by
    by_cases h : (0 : Fin (r + 1)) ∈ I
    · exact ⟨0, h, fun _ => rfl⟩
    · obtain ⟨j, hj⟩ := hI
      exact ⟨j, hj, fun h' => absurd h' h⟩
  have h0I' : ∀ s ∈ I.erase j0, s ≠ 0 := by
    rintro s hs rfl
    obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hs
    exact h2 (hj00 h3).symm
  let ν : Fin (I.erase j0).card ≃ (I.erase j0) := (I.erase j0).equivFin.symm
  have hex : ∀ l, ∃ i : Fin r, i.succ = (ν l : Fin (r + 1)) := fun l => Fin.exists_succ_eq.2 (h0I' _ (ν l).2)
  choose ν' hν' using hex
  have hνj0 : ∀ l, (ν l : Fin (r + 1)) ≠ j0 := fun l => (Finset.mem_erase.1 (ν l).2).1
  have hνI : ∀ l, (ν l : Fin (r + 1)) ∈ I := fun l => (Finset.mem_erase.1 (ν l).2).2
  have hνinj : ∀ l l', (ν l : Fin (r + 1)) = ν l' ↔ l = l' := fun l l' =>
    ⟨fun h => ν.injective (Subtype.ext h), fun h => by rw [h]⟩
  have hIcase : ∀ s ∈ I, s = j0 ∨ ∃ l, (ν l : Fin (r + 1)) = s := by
    intro s hs
    by_cases h : s = j0
    · exact Or.inl h
    · exact Or.inr ⟨ν.symm ⟨s, Finset.mem_erase.2 ⟨h, hs⟩⟩, by rw [Equiv.apply_symm_apply]⟩
  let b : Fin (I.erase j0).card → Fin r → ℤ := fun l => Pi.single (ν' l) 1
  let φ : (Fin r → ℤ) →+ (Fin (I.erase j0).card → ℤ) :=
    { toFun := fun a l => vertexExponent (ν l : Fin (r + 1)) a - vertexExponent j0 a
      map_zero' := by funext l; simp
      map_add' := fun a a' => by funext l; simp only [map_add, Pi.add_apply]; ring }
  have hφ : ∀ a l, φ a l = vertexExponent (ν l : Fin (r + 1)) a - vertexExponent j0 a := fun _ _ => rfl
  have htlb : ∀ l (s : Fin (r + 1)), vertexExponent s (b l) = if s = (ν l : Fin (r + 1)) then 1 else 0 := by
    intro l s
    refine Fin.cases ?_ (fun i => ?_) s
    · rw [vertexExponent_zero, if_neg (fun h => h0I' _ (ν l).2 h.symm)]
    · rw [vertexExponent_succ, ← hν' l]
      by_cases h : i = ν' l
      · rw [h, if_pos rfl]; simp [b]
      · rw [if_neg (fun h2 => h (Fin.succ_inj.1 h2))]; simp [b, Pi.single_apply, h]
  have hb : ∀ l, φ (b l) = Pi.single l 1 := by
    intro l
    funext l'
    rw [hφ, htlb, htlb, if_neg (hνj0 l).symm, sub_zero, Pi.single_apply]
    simp only [hνinj]
  have hβ0 : ∀ v : Fin (I.erase j0).card → ℤ, vertexExponent j0 (∑ l, v l • b l) = 0 := by
    intro v
    rw [map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_zsmul, htlb, if_neg (hνj0 l).symm, smul_zero]
  have hβν : ∀ (v : Fin (I.erase j0).card → ℤ) l, vertexExponent (ν l : Fin (r + 1)) (∑ l, v l • b l) = v l := by
    intro v l
    have h2 := congrFun (apply_sum_smul_eq_of_section φ b hb v) l
    rw [hφ, hβ0, sub_zero] at h2
    exact h2
  have hv0 : vk (ϖ : k) ≠ 0 := (Valuation.ne_zero_iff vk).2 ϖ.ne_zero
  have hvpos : 0 < vk (ϖ : k) := pos_iff_ne_zero.2 hv0
  have hker : ∀ a, φ a = 0 ↔ ∃ c : k, c ≠ 0 ∧ ∀ s ∈ I, vk (c * ((∏ i, standardSimplexVertex ϖ r s i ^ a i : kˣ) : k)) = 1 := by
    intro a
    constructor
    · intro h0
      refine ⟨(ϖ : k) ^ (-vertexExponent j0 a), zpow_ne_zero _ ϖ.ne_zero, fun s hs => ?_⟩
      have hs' : vertexExponent s a = vertexExponent j0 a := by
        rcases hIcase s hs with rfl | ⟨l, rfl⟩
        · rfl
        · have h2 := congrFun h0 l
          rw [hφ, Pi.zero_apply, sub_eq_zero] at h2
          exact h2
      rw [valuation_mul_prod_standardSimplexVertex_zpow, map_zpow₀, hs', ← zpow_add₀ hv0, neg_add_cancel, zpow_zero]
    · rintro ⟨c, hc0, hc⟩
      funext l
      have hvc : vk c ≠ 0 := (Valuation.ne_zero_iff vk).2 hc0
      have h2 := hc _ (hνI l)
      have h3 := hc _ hj0
      rw [valuation_mul_prod_standardSimplexVertex_zpow] at h2 h3
      have h4 : vk (ϖ : k) ^ vertexExponent (ν l : Fin (r + 1)) a = vk (ϖ : k) ^ vertexExponent j0 a := mul_left_cancel₀ hvc (h2.trans h3.symm)
      rw [hφ, Pi.zero_apply, sub_eq_zero]
      exact (zpow_right_inj₀ hvpos hϖ.ne).1 h4
  refine ⟨(I.erase j0).card, φ, b, fun v => ⟨_, apply_sum_smul_eq_of_section φ b hb v⟩, hb, ?_, ?_, ?_⟩
  · intro q'
    refine Iff.trans ?_ (hb' (q'.1, ∑ j, q'.2 j • b j))
    rw [mem_polytopeMonoid_standardSimplexVertex_iff]
    constructor
    · rintro ⟨h2, h3⟩ s hs
      show vk (q'.1 * ((∏ i, standardSimplexVertex ϖ r s i ^ (∑ j, q'.2 j • b j) i : kˣ) : k)) ≤ 1
      rw [valuation_mul_prod_standardSimplexVertex_zpow]
      rcases hIcase s hs with rfl | ⟨l, rfl⟩
      · rwa [hβ0, zpow_zero, mul_one]
      · have h4 := h3 l
        rw [map_mul, map_zpow₀] at h4
        rwa [hβν]
    · intro h
      refine ⟨?_, fun l => ?_⟩
      · have h2 : vk (q'.1 * ((∏ i, standardSimplexVertex ϖ r j0 i ^ (∑ j, q'.2 j • b j) i : kˣ) : k)) ≤ 1 := h j0 hj0
        rwa [valuation_mul_prod_standardSimplexVertex_zpow, hβ0, zpow_zero, mul_one] at h2
      · have h2 : vk (q'.1 * ((∏ i, standardSimplexVertex ϖ r (ν l : Fin (r + 1)) i ^ (∑ j, q'.2 j • b j) i : kˣ) : k)) ≤ 1 := h _ (hνI l)
        rw [valuation_mul_prod_standardSimplexVertex_zpow, hβν] at h2
        rwa [map_mul, map_zpow₀]
  · intro f hf
    rw [hker]
    exact ⟨f.1, (hFQ f hf).2, (ha f (hFQ f hf).1 (hFQ f hf).2).1 hf⟩
  · intro a h0
    obtain ⟨c, hc0, hc⟩ := (hker a).1 h0
    obtain ⟨f₂, hf₂, hq⟩ := (hb' (c, a)).1 (fun s hs => (hc s hs).le)
    have hne : c * f₂.1 ≠ 0 := mul_ne_zero hc0 (hFQ f₂ hf₂).2
    have hf₁ : ((c * f₂.1, a + f₂.2) : k × (Fin r → ℤ)) ∈ F := (ha _ hq hne).2 (fun s hs => by
      show vk (c * f₂.1 * ((∏ i, standardSimplexVertex ϖ r s i ^ (a + f₂.2) i : kˣ) : k)) = 1
      rw [mul_mul_prod_zpow_add, map_mul, hc s hs, (ha f₂ (hFQ f₂ hf₂).1 (hFQ f₂ hf₂).2).1 hf₂ s hs, one_mul])
    exact ⟨_, hf₁, f₂, hf₂, (add_sub_cancel_right a f₂.2).symm⟩

theorem quotient_polytopeMonoid_trivial_of_face_valuation_lt_one {r m : ℕ} (t : Fin m → Fin r → kˣ)
    (F : Set (k × (Fin r → ℤ))) (hFQ : ∀ f ∈ F, f ∈ polytopeMonoid vk t ∧ f.1 ≠ 0) (h1 : ((1 : k), (0 : Fin r → ℤ)) ∈ F)
    (hF : ∀ q ∈ polytopeMonoid vk t, ∀ q' ∈ polytopeMonoid vk t, q.1 ≠ 0 → q'.1 ≠ 0 →
      (((q.1 * q'.1, q.2 + q'.2) : k × (Fin r → ℤ)) ∈ F ↔ q ∈ F ∧ q' ∈ F))
    {c : k} (hc1 : vk c < 1) (hcF : (c, (0 : Fin r → ℤ)) ∈ F) :
    (∀ q' : k × (Fin 0 → ℤ), q' ∈ polytopeMonoid vk (fun s : Fin 0 => (s.elim0 : Fin 0 → kˣ)) ↔
        ∃ f ∈ F, ((q'.1 * f.1, ∑ j, q'.2 j • (fun j : Fin 0 => (j.elim0 : Fin r → ℤ)) j + f.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t) ∧
      ∀ a : Fin r → ℤ, ∃ f₁ ∈ F, ∃ f₂ ∈ F, a = f₁.2 - f₂.2 := by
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
  refine ⟨fun q' => ⟨fun _ => ?_, fun _ s => s.elim0⟩, fun a => ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_mul_mem_polytopeMonoid_of_valuation_lt_one hc1 t (q'.1, (0 : Fin r → ℤ))
    exact ⟨(c ^ n, 0), hpow n, by simpa [mul_comm] using hn⟩
  · obtain ⟨n, hn⟩ := exists_pow_mul_mem_polytopeMonoid_of_valuation_lt_one hc1 t ((1 : k), a)
    exact ⟨(c ^ n * 1, a), hall _ hn (mul_ne_zero (pow_ne_zero _ hc0) one_ne_zero), (1, 0), h1, by simp⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
