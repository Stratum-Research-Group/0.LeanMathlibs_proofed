import Desingularization.SemistableReduction.LevelModels.RationalCones.MaximalConeForms
import Desingularization.SemistableReduction.LevelModels.RationalCones.PowExponent

namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
open Desingularization.SemistableReduction.KnudsenMumfordWaterman

section
variable {r₀ r : ℕ}

theorem powExponent_add (c : ℕ) (a b : Fin (r₀ + 1) → ℤ) : powExponent c (a + b) = powExponent c a + powExponent c b := by
  funext j; by_cases hj : j = Fin.last r₀ <;> simp [powExponent, hj, mul_add]

def powMonomialClass (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (c : ℕ) : (Fin (r₀ + 1) → ℤ) →+ ((Fin r → ℤ) →+ ℤ) where
  toFun a := E (powExponent c a)
  map_zero' := by
    have : powExponent c (0 : Fin (r₀ + 1) → ℤ) = 0 := by funext j; simp [powExponent]
    rw [this, map_zero]
  map_add' a b := by rw [powExponent_add, map_add]

def dualConeMonoid (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (c : ℕ) (Vc : Finset (Fin r → ℤ)) :
    AddSubmonoid (Fin (r₀ + 1) → ℤ) where
  carrier := {a | ∀ v ∈ Vc, 0 ≤ powMonomialClass E c a v}
  zero_mem' := by intro v _; simp
  add_mem' := by
    intro a b ha hb v hv
    rw [map_add, AddMonoidHom.add_apply]; exact add_nonneg (ha v hv) (hb v hv)

def idealExponents (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (c : ℕ) (T : Finset (Finset (Fin r → ℤ)))
    (ω : (Fin r → ℤ) → ℤ) (k : ℕ) : Set (Fin (r₀ + 1) → ℤ) :=
  {a | ∀ t ∈ T, ∀ w ∈ t, (c : ℤ) * (ω w + k) ≤ powMonomialClass E c a w}

def exponentsAttainingOnMaximalCone (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (c : ℕ) (T : Finset (Finset (Fin r → ℤ)))
    (ω : (Fin r → ℤ) → ℤ) (k : ℕ) : Set (Fin (r₀ + 1) → ℤ) :=
  {a | ∃ s ∈ T, (∀ t ∈ T, s ⊆ t → t = s) ∧ (∀ v ∈ s, powMonomialClass E c a v = (c : ℤ) * (ω v + k)) ∧
    ∀ t ∈ T, ∀ v ∈ t, v ∉ s → (c : ℤ) * (ω v + k) < powMonomialClass E c a v}

theorem exponentsAttainingOnMaximalCone_subset_idealExponents (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (c : ℕ) (T : Finset (Finset (Fin r → ℤ)))
    (ω : (Fin r → ℤ) → ℤ) (k : ℕ) : exponentsAttainingOnMaximalCone E c T ω k ⊆ idealExponents E c T ω k := by
  classical
  rintro a ⟨s, -, -, h1, h2⟩ t ht w hw
  by_cases hws : w ∈ s
  · exact (h1 w hws).ge
  · exact (h2 t ht w hw hws).le

variable {Vc : Finset (Fin r → ℤ)} {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ} {T : Finset (Finset (Fin r → ℤ))}
  {ω : (Fin r → ℤ) → ℤ}

theorem addMonoidHom_ext_of_eq_on_maximal_cell (h : IsUnimodularTriangulation Vc ℓ c T) (hV : IsFullDimensional Vc) (hc : 1 ≤ c)
    {s : Finset (Fin r → ℤ)} (hs : s ∈ T) (hmax : ∀ t ∈ T, s ⊆ t → t = s) (φ ψ : (Fin r → ℤ) →+ ℤ)
    (hφ : ∀ v ∈ s, φ v = ψ v) : φ = ψ := by
  obtain ⟨X, -, -, -, hX4, -, -⟩ := exists_dualForms_of_isUnimodularTriangulation h hV hc hs hmax
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  refine AddMonoidHom.ext fun n => ?_
  have h1 := hX4 φ n
  have h2 := hX4 ψ n
  have : ∑ v ∈ s, X v n * φ v = ∑ v ∈ s, X v n * ψ v := Finset.sum_congr rfl fun v hv => by rw [hφ v hv]
  rw [this, ← h2] at h1
  exact mul_left_cancel₀ hc0 h1

theorem isStrictlyConcaveOn_mul_add (h : IsUnimodularTriangulation Vc ℓ c T) (hc : 1 ≤ c) (hω : IsStrictlyConcaveOn T ω) (k N : ℕ)
    (hN : 1 ≤ N) : IsStrictlyConcaveOn T (fun w => (N : ℤ) * ((c : ℤ) * (ω w + k))) := by
  intro s hs hmax
  obtain ⟨m, hm1, hm2⟩ := hω s hs hmax
  have hNp : (0 : ℤ) < N := by exact_mod_cast hN
  have hcp : (0 : ℤ) < c := by exact_mod_cast hc
  refine ⟨((N : ℤ) * c) • m + ((N : ℤ) * k) • ℓ, fun v hv => ?_, fun t ht v hv hvs => ?_⟩
  · have hl : ℓ v = c := (h.2.1 s hs).2.1 v hv
    simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul, hm1 v hv, hl]; ring
  · have hl : ℓ v = c := (h.2.1 t ht).2.1 v hv
    have h1 := hm2 t ht v hv hvs
    simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul, hl]
    have hpos : (0 : ℤ) < (N : ℤ) * c := mul_pos hNp hcp
    nlinarith

theorem exists_nsmul_sub_mem_dualConeMonoid_of_le_powMonomialClass (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (hℓ : E (Pi.single (Fin.last r₀) 1) = ℓ)
    (h : IsUnimodularTriangulation Vc ℓ c T) (hV : IsFullDimensional Vc) (hc : 1 ≤ c) (hω : IsStrictlyConcaveOn T ω) (k N : ℕ)
    (hN : 1 ≤ N) (y : Fin (r₀ + 1) → ℤ)
    (hy : ∀ t ∈ T, ∀ w ∈ t, (N : ℤ) * ((c : ℤ) * (ω w + k)) ≤ powMonomialClass E c y w) :
    ∃ (M : ℕ) (b : Fin M → (Fin (r₀ + 1) → ℤ)) (w : Fin M → ℕ), (∀ i, b i ∈ exponentsAttainingOnMaximalCone E c T ω k) ∧ 0 < ∑ i, w i ∧
      (∑ i, w i) • y - N • ∑ i, w i • b i ∈ dualConeMonoid E c Vc := by
  classical
  obtain ⟨M, N', s, m, w, hN', hs, hsum, hle⟩ := exists_nat_weighted_maximalConeForms_le h (isStrictlyConcaveOn_mul_add h hc hω k N hN) (powMonomialClass E c y) hy
  have hb : ∀ i, ∃ b : Fin (r₀ + 1) → ℤ, ∀ v ∈ s i, powMonomialClass E c b v = (c : ℤ) * (ω v + k) := by
    intro i
    obtain ⟨F, hF, -⟩ := exists_addEquiv_powExponent_of_maximal_cell E h hV hc hℓ (hs i).1 (hs i).2.1
    refine ⟨F.symm (fun v => ω v.1 + k), fun v hv => ?_⟩
    have := hF (F.symm (fun v => ω v.1 + k)) ⟨v, hv⟩
    rw [AddEquiv.apply_symm_apply] at this
    exact this.symm
  choose b hb using hb
  have hm : ∀ i, m i = (N : ℤ) • powMonomialClass E c (b i) := fun i =>
    addMonoidHom_ext_of_eq_on_maximal_cell h hV hc (hs i).1 (hs i).2.1 _ _ fun v hv => by
      rw [(hs i).2.2.1 v hv]; simp only [AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul, hb i v hv]
  have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
  refine ⟨M, b, w, fun i => ⟨s i, (hs i).1, (hs i).2.1, hb i, fun t ht v hv hvs => ?_⟩, by rw [hsum]; exact hN',
    fun v hv => ?_⟩
  · have := (hs i).2.2.2 t ht v hv hvs
    rw [hm i] at this
    simp only [AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    exact lt_of_mul_lt_mul_left this hNpos.le
  · have h1 := hle v hv
    have key : powMonomialClass E c ((∑ i, w i) • y - N • ∑ i, w i • b i) v =
        (N' : ℤ) * powMonomialClass E c y v - ∑ i, (w i : ℤ) * m i v := by
      rw [map_sub, map_nsmul, map_nsmul, map_sum, hsum]
      simp only [map_nsmul, AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.finsetSum_apply]
      simp only [nsmul_eq_mul, hm, AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [key]; linarith

theorem exists_nsmul_sub_mem_dualConeMonoid_of_mem_idealExponents (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (hℓ : E (Pi.single (Fin.last r₀) 1) = ℓ)
    (h : IsUnimodularTriangulation Vc ℓ c T) (hV : IsFullDimensional Vc) (hc : 1 ≤ c) (hω : IsStrictlyConcaveOn T ω) (k : ℕ) :
    ∀ a ∈ idealExponents E c T ω k, ∃ (M : ℕ) (b : Fin M → (Fin (r₀ + 1) → ℤ)) (w : Fin M → ℕ), (∀ i, b i ∈ exponentsAttainingOnMaximalCone E c T ω k) ∧
      0 < ∑ i, w i ∧ (∑ i, w i) • a - ∑ i, w i • b i ∈ dualConeMonoid E c Vc := by
  intro a ha
  obtain ⟨M, b, w, h1, h2, h3⟩ := exists_nsmul_sub_mem_dualConeMonoid_of_le_powMonomialClass E hℓ h hV hc hω k 1 le_rfl a (fun t ht w hw => by
    simpa using ha t ht w hw)
  exact ⟨M, b, w, h1, h2, by simpa using h3⟩

theorem exists_addEquiv_nonneg_of_mem_exponentsAttaining (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (hℓ : E (Pi.single (Fin.last r₀) 1) = ℓ)
    (h : IsUnimodularTriangulation Vc ℓ c T) (hV : IsFullDimensional Vc) (hc : 1 ≤ c) (hω : IsStrictlyConcaveOn T ω) (k : ℕ) :
    ∀ b ∈ exponentsAttainingOnMaximalCone E c T ω k, ∃ f : (Fin (r₀ + 1) → ℤ) ≃+ (Fin (r₀ + 1) → ℤ), (∀ a ∈ dualConeMonoid E c Vc, ∀ i, 0 ≤ f a i) ∧
      (∀ a ∈ idealExponents E c T ω k, ∀ i, 0 ≤ f (a - b) i) ∧ f (Pi.single (Fin.last r₀) 1) = (fun _ => 1) ∧
      ∀ x, (∀ i, 0 ≤ f x i) → ∃ n : ℕ, 0 < n ∧
        n • x ∈ dualConeMonoid E c Vc ⊔ AddSubmonoid.closure ((fun a => a - b) '' idealExponents E c T ω k) := by
  classical
  rintro b ⟨s, hs, hmax, hb1, hb2⟩
  obtain ⟨F, hF, hF1⟩ := exists_addEquiv_powExponent_of_maximal_cell E h hV hc hℓ hs hmax
  have hcard : Fintype.card s = r₀ + 1 := by
    have := (F.toIntLinearEquiv).finrank_eq
    simpa using this.symm
  let σ : Fin (r₀ + 1) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let f : (Fin (r₀ + 1) → ℤ) ≃+ (Fin (r₀ + 1) → ℤ) := F.trans (LinearEquiv.funCongrLeft ℤ ℤ σ).toAddEquiv
  have hf : ∀ a i, f a i = F a (σ i) := fun a i => rfl
  have hcp : (0 : ℤ) < c := by exact_mod_cast hc
  have hFP : ∀ a (v : s), (c : ℤ) * F a v = powMonomialClass E c a v := hF
  have hpos : ∀ a (v : s), 0 ≤ powMonomialClass E c a v → 0 ≤ F a v := fun a v hv => by
    rw [← hFP] at hv; exact (mul_nonneg_iff_of_pos_left hcp).1 hv
  refine ⟨f, fun a ha i => ?_, fun a ha i => ?_, ?_, fun x hx => ?_⟩
  · rw [hf]
    exact hpos a _ (nonneg_of_mem_rationalCone (powMonomialClass E c a) ha _ ((h.2.1 s hs).1 _ (σ i).2))
  · rw [hf]
    refine hpos _ _ ?_
    rw [map_sub, AddMonoidHom.sub_apply, hb1 _ (σ i).2]
    have := ha s hs _ (σ i).2
    linarith
  · funext i; rw [hf, hF1]
  · have hxs : ∀ v ∈ s, 0 ≤ powMonomialClass E c x v := by
      intro v hv
      have h1 := hx (σ.symm ⟨v, hv⟩)
      rw [hf, Equiv.apply_symm_apply] at h1
      rw [← hFP x ⟨v, hv⟩]; exact mul_nonneg hcp.le h1
    let N : ℕ := 1 + (T.biUnion id).sup fun w => (-(powMonomialClass E c x w)).toNat
    have hNw : ∀ t ∈ T, ∀ w ∈ t, -(powMonomialClass E c x w) ≤ (N : ℤ) := by
      intro t ht w hw
      have h1 : (-(powMonomialClass E c x w)).toNat ≤ (T.biUnion id).sup fun w => (-(powMonomialClass E c x w)).toNat :=
        Finset.le_sup (f := fun w => (-(powMonomialClass E c x w)).toNat) (Finset.mem_biUnion.2 ⟨t, ht, hw⟩)
      have h2 := Int.self_le_toNat (-(powMonomialClass E c x w))
      have h3 : ((-(powMonomialClass E c x w)).toNat : ℤ) ≤ (N : ℤ) := by
        have : (-(powMonomialClass E c x w)).toNat ≤ N := by omega
        exact_mod_cast this
      linarith
    have hN1 : 1 ≤ N := by omega
    have hNp : (0 : ℤ) < N := by exact_mod_cast hN1
    obtain ⟨M, b', w', hb', hw', hq⟩ := exists_nsmul_sub_mem_dualConeMonoid_of_le_powMonomialClass E hℓ h hV hc hω k N hN1 (N • b + x) (by
      intro t ht w hw
      rw [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
      by_cases hws : w ∈ s
      · rw [hb1 w hws]; have := hxs w hws; linarith
      · have h1 := hb2 t ht w hw hws
        have h2 := hNw t ht w hw
        nlinarith)
    refine ⟨∑ i, w' i, hw', ?_⟩
    have key : (∑ i, w' i) • x = ((∑ i, w' i) • (N • b + x) - N • ∑ i, w' i • b' i) +
        N • ∑ i, w' i • (b' i - b) := by
      have h1 : ∑ i, w' i • (b' i - b) = ∑ i, w' i • b' i - (∑ i, w' i) • b := by
        simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [h1, smul_add, smul_sub, smul_comm (∑ i, w' i) N b]; abel
    rw [key]
    refine AddSubmonoid.add_mem _ (AddSubmonoid.mem_sup_left hq) (AddSubmonoid.mem_sup_right ?_)
    refine AddSubmonoid.nsmul_mem _ (AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _ ?_ _) _
    exact AddSubmonoid.subset_closure ⟨b' i, exponentsAttainingOnMaximalCone_subset_idealExponents E c T ω k (hb' i), rfl⟩
end

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
