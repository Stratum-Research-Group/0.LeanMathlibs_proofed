import Foliation.AllRanks.Resolution.DatumInvariant
namespace Foliation.AllRanks.Resolution.DerivationDatum end Foliation.AllRanks.Resolution.DerivationDatum

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution

variable {M : Type*} [CommRing M]

lemma _root_.Foliation.AllRanks.Resolution.DerivationDatum.add_act' (Δ : DerivationDatum M) (v w : Fin Δ.rank → M) (m : M) : Δ.action (v + w) m = Δ.action v m + Δ.action w m := by
  unfold DerivationDatum.action; simp [add_mul, Finset.sum_add_distrib]

lemma _root_.Foliation.AllRanks.Resolution.DerivationDatum.smul_act' (Δ : DerivationDatum M) (c : M) (v : Fin Δ.rank → M) (m : M) : Δ.action (c • v) m = c * Δ.action v m := by
  unfold DerivationDatum.action; simp [Finset.mul_sum, mul_assoc]

lemma _root_.Foliation.AllRanks.Resolution.DerivationDatum.sum_act' (Δ : DerivationDatum M) {ι : Type*} (s : Finset ι) (v : ι → Fin Δ.rank → M) (m : M) :
    Δ.action (∑ c ∈ s, v c) m = ∑ c ∈ s, Δ.action (v c) m := by
  unfold DerivationDatum.action
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma _root_.Foliation.AllRanks.Resolution.DerivationDatum.act_single_one' (Δ : DerivationDatum M) (l : Fin Δ.rank) (m : M) : Δ.action (Pi.single l 1) m = Δ.derivation l m := by
  unfold DerivationDatum.action
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem exists_basis_completion_mod_prime (Δ : DerivationDatum M) (q : Ideal M) [hq : q.IsPrime] {n ρ : ℕ} (hr : Δ.rank = ρ + n)
    (x : Fin n → M) (Y : Fin n → Fin Δ.rank → M) (u : M) (hu : u ∉ q)
    (hY : ∀ i i', Δ.action (Y i) (x i') = if i = i' then u else 0) :
    ∃ (L : Fin ρ → Fin Δ.rank) (σ : Fin Δ.rank ≃ Fin n ⊕ Fin ρ),
      (Matrix.of fun l c => (Sum.elim Y (fun j => (Pi.single (L j) (1 : M) : Fin Δ.rank → M)) (σ c)) l).det ∉ q := by
  classical
  set κ := FractionRing (M ⧸ q)
  set φ : M →+* κ := (algebraMap (M ⧸ q) κ).comp (Ideal.Quotient.mk q) with hφ
  have hφ0 : ∀ m, φ m = 0 ↔ m ∈ q := by
    intro m
    rw [hφ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  set Yb : Fin n → Fin Δ.rank → κ := fun i l => φ (Y i l) with hYb
  have hind : LinearIndependent κ Yb := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i'
    have h1 : ∑ l, (∑ i, g i • Yb i) l * φ (Δ.derivation l (x i')) = 0 := by rw [hg]; simp
    have h2 : ∑ l, (∑ i, g i • Yb i) l * φ (Δ.derivation l (x i')) = g i' * φ u := by
      have : ∀ i, φ (Δ.action (Y i) (x i')) = ∑ l, Yb i l * φ (Δ.derivation l (x i')) := by
        intro i; simp [DerivationDatum.action, hYb, map_sum]
      calc ∑ l, (∑ i, g i • Yb i) l * φ (Δ.derivation l (x i'))
          = ∑ i, g i * ∑ l, Yb i l * φ (Δ.derivation l (x i')) := by
            have e : ∀ l, (∑ i, g i • Yb i) l * φ (Δ.derivation l (x i')) = ∑ i, g i * (Yb i l * φ (Δ.derivation l (x i'))) := by
              intro l
              rw [Finset.sum_apply, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
            rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
        _ = ∑ i, g i * φ (Δ.action (Y i) (x i')) := by simp only [this]
        _ = g i' * φ u := by
            simp only [hY]
            rw [Finset.sum_eq_single i']
            · simp
            · intro b _ hb; simp [hb]
            · simp
    have hu' : φ u ≠ 0 := fun h => hu ((hφ0 u).1 h)
    have := h1.symm.trans h2
    exact (mul_eq_zero.1 this.symm).resolve_right hu'
  set std : Fin Δ.rank → (Fin Δ.rank → κ) := fun l => Pi.single l 1 with hstd
  have hs : LinearIndepOn κ id (Set.range Yb) := (linearIndepOn_id_range_iff hind.injective).mpr hind
  have hst : Set.range Yb ⊆ Set.range Yb ∪ Set.range std := Set.subset_union_left
  have hspan_std : (⊤ : Submodule κ (Fin Δ.rank → κ)) ≤ Submodule.span κ (Set.range std) := by
    have := (Pi.basisFun κ (Fin Δ.rank)).span_eq
    rw [show Set.range std = Set.range (Pi.basisFun κ (Fin Δ.rank)) by
      ext v; simp [hstd, Pi.basisFun_apply]]
    rw [this]
  have ht : (⊤ : Submodule κ (Fin Δ.rank → κ)) ≤ Submodule.span κ (Set.range Yb ∪ Set.range std) :=
    hspan_std.trans (Submodule.span_mono Set.subset_union_right)
  set b := hs.extend hst with hb
  have hbt : b ⊆ Set.range Yb ∪ Set.range std := hs.extend_subset hst
  have hsb : Set.range Yb ⊆ b := hs.subset_extend hst
  have hbli : LinearIndepOn κ id b := hs.linearIndepOn_extend hst
  have hbsp : Set.range Yb ∪ Set.range std ⊆ Submodule.span κ b := by
    simpa using hs.subset_span_extend hst
  let S := {l : Fin Δ.rank // std l ∈ b ∧ std l ∉ Set.range Yb}
  let f : Fin n ⊕ S → (Fin Δ.rank → κ) := Sum.elim Yb (fun l => std l.1)
  have hstd_inj : Function.Injective std := by
    intro l l' h
    have := congrFun h l
    by_contra hne
    simp [hstd, Pi.single_apply, Ne.symm hne] at this
  have hf_inj : Function.Injective f := by
    rintro (i | l) (i' | l') h
    · exact congrArg Sum.inl (hind.injective h)
    · exact absurd ⟨i, h⟩ l'.2.2
    · exact absurd ⟨i', h.symm⟩ l.2.2
    · exact congrArg Sum.inr (Subtype.ext (hstd_inj h))
  have hf_range : Set.range f = b := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i | l, rfl⟩
      · exact hsb ⟨i, rfl⟩
      · exact l.2.1
    · intro v hv
      rcases hbt hv with ⟨i, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨Sum.inl i, rfl⟩
      · by_cases hl : std l ∈ Set.range Yb
        · obtain ⟨i, hi⟩ := hl; exact ⟨Sum.inl i, hi⟩
        · exact ⟨Sum.inr ⟨l, hv, hl⟩, rfl⟩
  have hf_li : LinearIndependent κ f := by
    rw [← hf_range] at hbli
    exact (linearIndepOn_id_range_iff hf_inj).mp hbli
  have hf_sp : (⊤ : Submodule κ (Fin Δ.rank → κ)) ≤ Submodule.span κ (Set.range f) := by
    rw [hf_range]
    exact ht.trans (Submodule.span_le.2 hbsp)
  let B := Module.Basis.mk hf_li hf_sp
  have hcard : Fintype.card (Fin n ⊕ S) = Δ.rank := by
    have := Module.finrank_eq_card_basis B
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  have hcardS : Fintype.card S = ρ := by
    rw [Fintype.card_sum, Fintype.card_fin] at hcard; omega
  let e : S ≃ Fin ρ := Fintype.equivFinOfCardEq hcardS
  let L : Fin ρ → Fin Δ.rank := fun j => (e.symm j).1
  have hcard2 : Fintype.card (Fin Δ.rank) = Fintype.card (Fin n ⊕ Fin ρ) := by
    simp [Fintype.card_sum]; omega
  let σ : Fin Δ.rank ≃ Fin n ⊕ Fin ρ := Fintype.equivOfCardEq hcard2
  refine ⟨L, σ, ?_⟩
  set Z := Matrix.of fun l c => (Sum.elim Y (fun j => (Pi.single (L j) (1 : M) : Fin Δ.rank → M)) (σ c)) l with hZ
  intro hdet
  have hdet' : (Z.map φ).det = 0 := by
    have hm := RingHom.map_det φ Z
    rw [RingHom.mapMatrix_apply] at hm
    rw [← hm, (hφ0 _).2 hdet]
  have hcols0 : ∀ c l, (Z.map φ) l c = (f ∘ (Sum.map id e.symm) ∘ σ) c l := by
    intro c l
    simp only [Matrix.map_apply, hZ, Matrix.of_apply, Function.comp_apply]
    cases hσ : σ c with
    | inl i => simp [f, hYb]
    | inr j =>
      simp only [Sum.elim_inr, Sum.map_inr, f, hstd, L]
      by_cases h : l = (e.symm j).1
      · subst h; simp
      · simp [Pi.single_apply, h]
  have hcols : (Z.map φ).col = f ∘ (Sum.map id e.symm) ∘ σ := by
    funext c l
    simp only [Matrix.col, Matrix.transpose_apply]
    exact hcols0 c l
  have hli : LinearIndependent κ (Z.map φ).col := by
    rw [hcols]
    exact (hf_li.comp _ ((Sum.map_injective.2 ⟨Function.injective_id, e.symm.injective⟩))).comp _ σ.injective
  rw [Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hdet'] at hli
  exact not_isUnit_zero hli

theorem exists_splitting_near_prime (Δ : DerivationDatum M) (q : Ideal M) [hq : q.IsPrime] {n ρ : ℕ} (hr : Δ.rank = ρ + n)
    (x : Fin n → M) (Y : Fin n → Fin Δ.rank → M) (u : M) (hu : u ∉ q)
    (hY : ∀ i i', Δ.action (Y i) (x i') = if i = i' then u else 0) :
    ∃ (Y' : Fin n → Fin Δ.rank → M) (η : Fin ρ → Fin Δ.rank → M) (U : M), U ∉ q ∧
      (∀ i i', Δ.action (Y' i) (x i') = if i = i' then U else 0) ∧ (∀ j i, Δ.action (η j) (x i) = 0) ∧
      ∀ h : Fin Δ.rank → M, ∃ d : Fin ρ → M, ∀ m,
        U ^ (1 + 1) * Δ.action h m = ∑ i, U ^ 1 * Δ.action h (x i) * Δ.action (Y' i) m + ∑ j, d j * Δ.action (η j) m := by
  classical
  obtain ⟨L, σ, hdet⟩ := exists_basis_completion_mod_prime Δ q hr x Y u hu hY
  set col : Fin n ⊕ Fin ρ → Fin Δ.rank → M := Sum.elim Y (fun j => (Pi.single (L j) (1 : M) : Fin Δ.rank → M)) with hcol
  set Z : Matrix (Fin Δ.rank) (Fin Δ.rank) M := Matrix.of fun l c => col (σ c) l with hZ
  set δZ := Z.det
  let η : Fin ρ → Fin Δ.rank → M := fun j => u • (Pi.single (L j) 1 : Fin Δ.rank → M) - ∑ i, Δ.derivation (L j) (x i) • Y i
  have hη : ∀ j m, Δ.action (η j) m = u * Δ.derivation (L j) m - ∑ i, Δ.derivation (L j) (x i) * Δ.action (Y i) m := by
    intro j m
    have : η j = u • (Pi.single (L j) 1 : Fin Δ.rank → M) + (-1 : M) • ∑ i, Δ.derivation (L j) (x i) • Y i := by
      simp [η, sub_eq_add_neg]
    rw [this, DerivationDatum.add_act', DerivationDatum.smul_act', DerivationDatum.smul_act', DerivationDatum.act_single_one', DerivationDatum.sum_act']
    simp only [DerivationDatum.smul_act']; ring
  refine ⟨fun i => δZ • Y i, η, u * δZ, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases hq.mem_or_mem h with h | h
    · exact hu h
    · exact hdet h
  · intro i i'
    rw [DerivationDatum.smul_act', hY]; split_ifs <;> ring
  · intro j i'
    rw [hη]
    simp only [hY, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']; simp [mul_comm]
  · intro h
    set w := Z.adjugate.mulVec h
    have hvec : δZ • h = ∑ c, w c • col (σ c) := by
      have h1 : Z.mulVec w = δZ • h := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← h1]
      funext l
      simp [Matrix.mulVec, dotProduct, hZ, Finset.sum_apply, mul_comm]
    have e1 : ∀ m, δZ * Δ.action h m = ∑ i, w (σ.symm (Sum.inl i)) * Δ.action (Y i) m +
        ∑ j, w (σ.symm (Sum.inr j)) * Δ.derivation (L j) m := by
      intro m
      rw [← DerivationDatum.smul_act', hvec, DerivationDatum.sum_act']
      simp only [DerivationDatum.smul_act']
      rw [← Equiv.sum_comp σ.symm, Fintype.sum_sum_type]
      simp [hcol, DerivationDatum.act_single_one']
    set a : Fin n → M := fun i => w (σ.symm (Sum.inl i))
    set bb : Fin ρ → M := fun j => w (σ.symm (Sum.inr j))
    have e3 : ∀ i', δZ * Δ.action h (x i') = a i' * u + ∑ j, bb j * Δ.derivation (L j) (x i') := by
      intro i'
      rw [e1]
      congr 1
      simp only [hY, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']; simp; rfl
    refine ⟨fun j => u * δZ * bb j, fun m => ?_⟩
    have e2 : ∀ j, u * Δ.derivation (L j) m = Δ.action (η j) m + ∑ i, Δ.derivation (L j) (x i) * Δ.action (Y i) m := by
      intro j; rw [hη]; ring
    have hY1 : ∑ i, (u * δZ) ^ 1 * Δ.action h (x i) * Δ.action (δZ • Y i) m =
        (u * δZ) * ∑ i, (a i * u + ∑ j, bb j * Δ.derivation (L j) (x i)) * Δ.action (Y i) m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [DerivationDatum.smul_act', ← e3]; ring
    have hη1 : ∑ j, u * δZ * bb j * Δ.action (η j) m =
        (u * δZ) * ∑ j, bb j * (u * Δ.derivation (L j) m - ∑ i, Δ.derivation (L j) (x i) * Δ.action (Y i) m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e2]; ring
    rw [hY1, hη1]
    have t1 : ∑ i, (a i * u + ∑ j, bb j * Δ.derivation (L j) (x i)) * Δ.action (Y i) m =
        ∑ i, u * (a i * Δ.action (Y i) m) + ∑ i, ∑ j, bb j * Δ.derivation (L j) (x i) * Δ.action (Y i) m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_mul, Finset.sum_mul]; ring
    have t2 : ∑ j, bb j * (u * Δ.derivation (L j) m - ∑ i, Δ.derivation (L j) (x i) * Δ.action (Y i) m) =
        ∑ j, u * (bb j * Δ.derivation (L j) m) - ∑ j, ∑ i, bb j * Δ.derivation (L j) (x i) * Δ.action (Y i) m := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have t3 : ∑ j, ∑ i, bb j * Δ.derivation (L j) (x i) * Δ.action (Y i) m =
        ∑ i, ∑ j, bb j * Δ.derivation (L j) (x i) * Δ.action (Y i) m := Finset.sum_comm
    rw [t1, t2, t3, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination (u * δZ * u) * (e1 m)

end Foliation.AllRanks.Global.Stages
