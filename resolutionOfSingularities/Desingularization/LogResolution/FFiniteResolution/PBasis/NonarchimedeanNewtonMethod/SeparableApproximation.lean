import Desingularization.LogResolution.FFiniteResolution.PBasis.NonarchimedeanNewtonMethod.TruncatedExpansionValuation
open scoped NNReal
open MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

theorem mul_mul_pow_le_half_of_le (p : ℕ) (hp2 : 2 ≤ p) {Tb L r d : ℝ≥0} (hTb : 1 ≤ Tb) (hL : 1 ≤ L)
    (hr : r = min 1 (1 / (2 * Tb * L ^ p))) (hd : d ≤ r) : Tb * (L * d) ^ p ≤ d / 2 := by
  have hr1 : r ≤ 1 := hr ▸ min_le_left _ _
  have hr2 : r ≤ 1 / (2 * Tb * L ^ p) := hr ▸ min_le_right _ _
  have hd1 : d ≤ 1 := hd.trans hr1
  have hpos : 0 < Tb * L ^ p :=
    mul_pos (lt_of_lt_of_le one_pos hTb) (pow_pos (lt_of_lt_of_le one_pos hL) _)
  have hdp : d ^ p ≤ d * r := by
    have e : d ^ p = d * d ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [e]
    refine mul_le_mul' le_rfl ?_
    calc d ^ (p - 1) ≤ d ^ 1 := pow_le_pow_of_le_one zero_le hd1 (by omega)
      _ = d := pow_one d
      _ ≤ r := hd
  have h3 : Tb * L ^ p * r ≤ 1 / 2 := by
    calc Tb * L ^ p * r ≤ Tb * L ^ p * (1 / (2 * Tb * L ^ p)) := mul_le_mul' le_rfl hr2
      _ = 1 / 2 := by
        rw [mul_one_div, mul_assoc, div_mul_eq_div_div_swap, div_self hpos.ne']
  calc Tb * (L * d) ^ p = Tb * L ^ p * d ^ p := by rw [mul_pow, mul_assoc]
    _ ≤ Tb * L ^ p * (d * r) := mul_le_mul' le_rfl hdp
    _ = d * (Tb * L ^ p * r) := by ring
    _ ≤ d * (1 / 2) := mul_le_mul' le_rfl h3
    _ = d / 2 := mul_one_div d 2

theorem exists_mul_pow_lt_of_lt_one (p : ℕ) (hp1 : 1 ≤ p) {Tb L ρ0 η : ℝ≥0} (hTb : 1 ≤ Tb) (hL : 1 ≤ L) (hρ : ρ0 < 1)
    (hη : 0 < η) : ∃ N : ℕ, ∀ n ≥ N, Tb * (L * ρ0 ^ (n + 1)) ^ p < η := by
  have hpos : 0 < Tb * L ^ p :=
    mul_pos (lt_of_lt_of_le one_pos hTb) (pow_pos (lt_of_lt_of_le one_pos hL) _)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hη hpos) hρ
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (ρ0 ^ (n + 1)) ^ p ≤ ρ0 ^ (n + 1) :=
    pow_le_of_le_one zero_le (pow_le_one' hρ.le _) (by omega)
  have h2 : ρ0 ^ (n + 1) ≤ ρ0 ^ N := pow_le_pow_of_le_one zero_le hρ.le (by omega)
  calc Tb * (L * ρ0 ^ (n + 1)) ^ p = Tb * L ^ p * (ρ0 ^ (n + 1)) ^ p := by rw [mul_pow, mul_assoc]
    _ ≤ Tb * L ^ p * ρ0 ^ N := mul_le_mul' le_rfl (h1.trans h2)
    _ < Tb * L ^ p * (η / (Tb * L ^ p)) := mul_lt_mul_of_pos_left hN hpos
    _ = η := mul_div_cancel₀ η hpos.ne'

section
variable (p : ℕ) {E : Type*} [Field E] (K0 : Subfield E)
variable {kst : Type*} [Field kst] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {γ J : Type*} [Fintype γ] [DecidableEq γ] [Fintype J]
variable (w : Valuation E ℝ≥0)

theorem exists_separable_approximation [hp : Fact p.Prime] [CharP E p] (hc : IsCompleteValuation w) (R0 : Subring E)
    (s : α ⊕ β → kst) (χ : kst →+* E) {Jc : Type*} [Fintype Jc] (eI : Jc → α ⊕ β → ℕ) (ex : kst → Jc → kst)
    (hex : ∀ c, c = ∑ I, (∏ i, s i ^ eI I i) * ex c I ^ p)
    (c0 : α → K0) (hc0 : ∀ i, (c0 i : E) = χ (s (Sum.inl i)))
    (alK : kst → K0) (hal1 : ∀ c, w (alK c : E) ≤ 1) {ρ0 : ℝ≥0} (hρ : ρ0 < 1) (hcl : ∀ c, w (χ c - alK c) ≤ ρ0)
    (P : γ ⊕ β → J → MvPolynomial γ kst) (T : J → K0) (g : γ → E)
    (hP : ∀ j, Sum.elim g (fun k => χ (s (Sum.inr k))) j = ∑ I, (T I : E) * (eval₂ χ g (P j I)) ^ p)
    (hCoordMemSubring : ∀ I, (T I : E) ∈ R0) (hRal : ∀ c, (alK c : E) ∈ R0) (hRχ : ∀ c, χ c ∈ R0) (hRg : ∀ i, g i ∈ R0)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ (h' : γ → E) (z' : β → E), (∀ i, w (h' i - g i) < δ) ∧
      (∀ k, w (z' k - (χ (s (Sum.inr k)) - alK (s (Sum.inr k)))) < δ) ∧
      (∀ i, h' i ∈ closure w R0) ∧ (∀ k, z' k ∈ closure w R0) ∧
      (∀ i, IsIntegral K0 (h' i) ∧ IsSeparable K0 (h' i)) ∧ (∀ k, IsIntegral K0 (z' k) ∧ IsSeparable K0 (z' k)) ∧
      (∀ i, g i ∈ closure w (Subfield.closure ((K0 : Set E) ∪ Set.range h' ∪ Set.range z'))) ∧
      (∀ c, χ c ∈ closure w (Subfield.closure ((K0 : Set E) ∪ Set.range h' ∪ Set.range z'))) := by
  classical
  have hp2 := hp.out.two_le
  have hρ1 : ρ0 ≤ 1 := hρ.le
  have hs1 : ∀ i, w (χ (s i)) ≤ 1 := fun i => by
    have e : χ (s i) = (χ (s i) - alK (s i)) + alK (s i) := by ring
    rw [e]; exact (Valuation.map_add _ _ _).trans (max_le ((hcl _).trans hρ1) (hal1 _))
  have h0 : ∀ i, w (c0 i : E) ≤ 1 := fun i => by rw [hc0]; exact hs1 _
  set Dm : ℕ := Finset.univ.sup fun jI : (γ ⊕ β) × J =>
    (P jI.1 jI.2).support.sup fun m => ∑ i ∈ m.support, m i
  have hdeg : ∀ j I, ∀ m ∈ (P j I).support, ∑ i ∈ m.support, m i ≤ Dm := fun j I m hm =>
    (Finset.le_sup (f := fun m : γ →₀ ℕ => ∑ i ∈ m.support, m i) hm).trans
      (Finset.le_sup (f := fun jI : (γ ⊕ β) × J =>
        (P jI.1 jI.2).support.sup fun m => ∑ i ∈ m.support, m i)
        (Finset.mem_univ (j, I)))
  set B : ℝ≥0 := max 1 (supValuation w g)
  have hB : 1 ≤ B := le_max_left _ _
  have hgB : ∀ i, w (g i) ≤ B := fun i => (le_supValuation w g i).trans (le_max_right _ _)
  set Tb : ℝ≥0 := max 1 (supValuation w fun I => (T I : E))
  have hTb : 1 ≤ Tb := le_max_left _ _
  have hT : ∀ I, w (T I : E) ≤ Tb := fun I =>
    (le_supValuation w (fun I => (T I : E)) I).trans (le_max_right _ _)
  set L : ℝ≥0 := B ^ Dm
  have hL : 1 ≤ L := one_le_pow₀ hB
  set r : ℝ≥0 := min 1 (1 / (2 * Tb * L ^ p)) with hr
  have hr0 : 0 < r := lt_min one_pos (by
    have : 0 < 2 * Tb * L ^ p := by positivity
    positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  set xpt : γ ⊕ β → E := Sum.elim g (fun k => χ (s (Sum.inr k)))
  set Ψ : ℕ → (γ ⊕ β → E) → (γ ⊕ β → E) := fun n V j =>
    aeval V (systemRightSide p K0 eI ex c0 alK P T n j)
  set eps : ℕ → ℝ≥0 := fun n => Tb * (L * ρ0 ^ (n + 1)) ^ p
  have hfix : ∀ n, supValuation w (Ψ n xpt - xpt) ≤ eps n := fun n => supValuation_le w fun j =>
    valuation_aeval_systemRightSide_sub_self_le p K0 w s χ hex hρ1 hcl hc0 hs1 g hP hB hgB hT Dm hdeg n j
  have hbnd : ∀ V : γ ⊕ β → E, supValuation w (V - xpt) ≤ r →
      (∀ i, w (V (Sum.inl i)) ≤ B) ∧ (∀ k, w (V (Sum.inr k)) ≤ 1) := by
    intro V hV
    have key : ∀ l, w (V l) ≤ max r (w (xpt l)) := fun l => by
      have e : V l = (V l - xpt l) + xpt l := by ring
      rw [e]
      exact (Valuation.map_add _ _ _).trans (max_le_max (le_supValuation w (V - xpt) l |>.trans hV) le_rfl)
    refine ⟨fun i => (key _).trans (max_le (hr1.trans hB) (by simpa [xpt] using hgB i)),
      fun k => (key _).trans (max_le hr1 (by simpa [xpt] using hs1 _))⟩
  have hcon : ∀ n V V', supValuation w (V - xpt) ≤ r → supValuation w (V' - xpt) ≤ r →
      supValuation w (Ψ n V - Ψ n V') ≤ supValuation w (V - V') / 2 := by
    intro n V V' hV hV'
    have hd : supValuation w (V - V') ≤ r :=
      (supValuation_sub_le_max w V xpt V').trans (max_le hV (by rw [supValuation_sub_comm]; exact hV'))
    obtain ⟨h1, h2⟩ := hbnd V hV
    obtain ⟨h1', h2'⟩ := hbnd V' hV'
    refine supValuation_le w fun j => ?_
    refine (valuation_aeval_systemRightSide_sub_le w Dm hdeg hal1 h0 hT hB h1 h2 h1' h2' (fun l => le_supValuation w (V - V') l) n j).trans ?_
    exact mul_mul_pow_le_half_of_le p hp2 hTb hL hr hd
  have heps : ∀ η : ℝ≥0, 0 < η → ∃ N, ∀ n ≥ N, eps n < η := fun η hη =>
    exists_mul_pow_lt_of_lt_one p (by omega) hTb hL hρ hη
  have h00 : supValuation w (xpt - xpt) ≤ r := by rw [sub_self]; exact supValuation_zero_le w r
  have hxR : ∀ l, xpt l ∈ R0 := fun l => by
    cases l with
    | inl i => simpa [xpt] using hRg i
    | inr k => simpa [xpt] using hRχ _
  have hc0R : ∀ i, (c0 i : E) ∈ R0 := fun i => by rw [hc0]; exact hRχ _
  obtain ⟨N1, hN1⟩ := heps (min δ r) (lt_min hδ hr0)
  have hε1 : eps N1 < min δ r := hN1 N1 le_rfl
  obtain ⟨Y, hYfix, hYnv, hYcl⟩ := exists_apply_eq_self_mem_closure_of_contracting w hc (Ψ N1) xpt xpt r (eps N1)
    (hε1.le.trans (min_le_right _ _))
    h00 (hcon N1) (hfix N1) R0 hxR (fun V hV j => aeval_systemRightSide_mem R0 hCoordMemSubring hRal hc0R hV N1 j)
  set h' : γ → E := fun i => Y (Sum.inl i)
  set z' : β → E := fun k => Y (Sum.inr k) - alK (s (Sum.inr k))
  have hYδ : ∀ l, w (Y l - xpt l) < δ := fun l =>
    ((le_supValuation w (Y - xpt) l).trans hYnv).trans_lt (hε1.trans_le (min_le_left _ _))
  have hsep : ∀ l, IsIntegral K0 (Y l) ∧ IsSeparable K0 (Y l) := by
    refine isIntegral_and_isSeparable_of_jacobian_det_ne_zero (fun j => X j - systemRightSide p K0 eI ex c0 alK P T N1 j) Y (fun j => ?_) ?_
    · rw [map_sub, aeval_X]
      have := congrFun hYfix j
      simp only [Ψ] at this
      rw [this, sub_self]
    · have hM : (Matrix.of fun i j =>
          aeval Y (pderiv j (X i - systemRightSide p K0 eI ex c0 alK P T N1 i))) = 1 := by
        ext i j
        rw [Matrix.of_apply, map_sub, pderiv_systemRightSide, sub_zero, pderiv_X, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_apply, hij, Ne.symm hij]
      rw [hM, Matrix.det_one]; exact one_ne_zero
  have hsepz : ∀ k, IsIntegral K0 (z' k) ∧ IsSeparable K0 (z' k) := fun k => by
    have h2 : IsSeparable K0 (z' k) :=
      Field.isSeparable_sub (hsep (Sum.inr k)).2 (isSeparable_algebraMap (alK (s (Sum.inr k))))
    exact ⟨h2.isIntegral, h2⟩
  set K1 : Subfield E := Subfield.closure ((K0 : Set E) ∪ Set.range h' ∪ Set.range z')
  have hK01 : ∀ a ∈ K0, a ∈ K1 := fun a ha => Subfield.subset_closure (Or.inl (Or.inl ha))
  have hY1 : ∀ l, Y l ∈ K1 := fun l => by
    cases l with
    | inl i => exact Subfield.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    | inr k =>
      have e : Y (Sum.inr k) = z' k + alK (s (Sum.inr k)) := by simp [z']
      rw [e]
      exact K1.add_mem (Subfield.subset_closure (Or.inr ⟨k, rfl⟩)) (hK01 _ (alK _).2)
  have hYr : supValuation w (Y - xpt) ≤ r := hYnv.trans (hε1.le.trans (min_le_right _ _))
  have hxK1 : ∀ l, xpt l ∈ closure w K1 := by
    intro l
    refine mem_closure_of_mem_closure_closure w ((mem_closure_iff w).2 fun η hη => ?_)
    obtain ⟨N2, hN2⟩ := heps (min η r) (lt_min hη hr0)
    have hε2 := hN2 N2 le_rfl
    obtain ⟨Y2, -, hY2nv, hY2cl⟩ := exists_apply_eq_self_mem_closure_of_contracting w hc (Ψ N2) xpt Y r (eps N2)
      (hε2.le.trans (min_le_right _ _))
      hYr (hcon N2) (hfix N2) K1 hY1
      (fun V hV j => aeval_systemRightSide_mem K1.toSubring (fun I => hK01 _ (T I).2) (fun c => hK01 _ (alK c).2)
        (fun i => hK01 _ (c0 i).2) hV N2 j)
    refine ⟨Y2 l, hY2cl l, ?_⟩
    rw [Valuation.map_sub_swap]
    exact ((le_supValuation w (Y2 - xpt) l).trans hY2nv).trans_lt (hε2.trans_le (min_le_left _ _))
  have hχK1 : ∀ c, χ c ∈ closure w K1 := by
    intro c
    refine mem_closure_of_mem_closure_closure w ((mem_closure_iff w).2 fun η hη => ?_)
    obtain ⟨N3, hN3⟩ := exists_pow_lt_of_lt_one hη hρ
    refine ⟨aeval (fun k => χ (s (Sum.inr k))) (truncatedExpansion p K0 eI ex c0 alK N3 c), ?_, ?_⟩
    · exact aeval_truncatedExpansion_mem (closureSubfield w K1).toSubring (fun c => subset_closure w _ (hK01 _ (alK c).2))
        (fun i => subset_closure w _ (hK01 _ (c0 i).2))
        (fun k => (by simpa [xpt] using hxK1 (Sum.inr k) : χ (s (Sum.inr k)) ∈ _root_.Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation.closure w K1)) N3 c
    · refine (valuation_sub_aeval_truncatedExpansion_le p K0 w s χ hex hρ1 hcl hc0 hs1 N3 c).trans_lt ?_
      exact (pow_le_pow_of_le_one zero_le hρ1 (Nat.le_succ N3)).trans_lt hN3
  refine ⟨h', z', fun i => by simpa [xpt] using hYδ (Sum.inl i), fun k => ?_, fun i => hYcl _,
    fun k => ?_, fun i => hsep _, hsepz, fun i => by simpa [xpt] using hxK1 (Sum.inl i), hχK1⟩
  · have e : z' k - (χ (s (Sum.inr k)) - alK (s (Sum.inr k))) = Y (Sum.inr k) - xpt (Sum.inr k) := by
      simp [z', xpt]
    rw [e]; exact hYδ _
  · exact (closureSubring w R0).sub_mem (hYcl _) (subset_closure w _ (hRal _))

theorem exists_separable_approximation_of_pBasis [hp : Fact p.Prime] [CharP E p] (hc : IsCompleteValuation w) (R0 : Subring E)
    (s : α ⊕ β → kst) (χ : kst →+* E) (ex : kst → (α ⊕ β → Fin p) → kst)
    (hex : ∀ c, c = ∑ I, (∏ i, s i ^ (I i : ℕ)) * ex c I ^ p)
    (c0 : α → K0) (hc0 : ∀ i, (c0 i : E) = χ (s (Sum.inl i)))
    (alK : kst → K0) (hal1 : ∀ c, w (alK c : E) ≤ 1) {ρ0 : ℝ≥0} (hρ : ρ0 < 1) (hcl : ∀ c, w (χ c - alK c) ≤ ρ0)
    (P : γ ⊕ β → J → MvPolynomial γ kst) (T : J → K0) (g : γ → E)
    (hP : ∀ j, Sum.elim g (fun k => χ (s (Sum.inr k))) j = ∑ I, (T I : E) * (eval₂ χ g (P j I)) ^ p)
    (hCoordMemSubring : ∀ I, (T I : E) ∈ R0) (hRal : ∀ c, (alK c : E) ∈ R0) (hRχ : ∀ c, χ c ∈ R0) (hRg : ∀ i, g i ∈ R0)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ (h' : γ → E) (z' : β → E), (∀ i, w (h' i - g i) < δ) ∧
      (∀ k, w (z' k - (χ (s (Sum.inr k)) - alK (s (Sum.inr k)))) < δ) ∧
      (∀ i, h' i ∈ closure w R0) ∧ (∀ k, z' k ∈ closure w R0) ∧
      (∀ i, IsIntegral K0 (h' i) ∧ IsSeparable K0 (h' i)) ∧ (∀ k, IsIntegral K0 (z' k) ∧ IsSeparable K0 (z' k)) ∧
      (∀ i, g i ∈ closure w (Subfield.closure ((K0 : Set E) ∪ Set.range h' ∪ Set.range z'))) ∧
      (∀ c, χ c ∈ closure w (Subfield.closure ((K0 : Set E) ∪ Set.range h' ∪ Set.range z'))) := by
  set eI : (α ⊕ β → Fin p) → α ⊕ β → ℕ := fun I i => (I i : ℕ) with heI
  have hex' : ∀ c, c = ∑ I, (∏ i, s i ^ eI I i) * ex c I ^ p := hex
  exact exists_separable_approximation p K0 w hc R0 s χ (Jc := α ⊕ β → Fin p) eI ex hex' c0 hc0 alK hal1 hρ hcl P T g hP
    hCoordMemSubring hRal hRχ hRg δ hδ

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation
