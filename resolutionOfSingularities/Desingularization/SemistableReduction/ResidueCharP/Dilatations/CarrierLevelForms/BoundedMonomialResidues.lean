import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatationOverPerfectField
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BoundedDivisibilityOrder
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialResidueCoordinates
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {R B : Subalgebra vk.integer K}

theorem div_mem_of_mem_span (hRB : R ≤ B) {S : Set K} {η : K} (h : ∀ w ∈ S, w / η ∈ B) : ∀ w ∈ Submodule.span R S, w / η ∈ B := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul r x _ hx =>
    have : (r • x) / η = (r : K) * (x / η) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    rw [this]; exact mul_mem (hRB r.2) hx

theorem div_mul_mem_of_mem_mul {N N' : Submodule R K} {η η' : K} (h : ∀ w ∈ N, w / η ∈ B) (h' : ∀ w ∈ N', w / η' ∈ B) : ∀ w ∈ N * N', w / (η * η') ∈ B := by
  intro w hw
  induction hw using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb => rw [← div_mul_div_comm]; exact mul_mem (h a ha) (h' b hb)
  | add x _ y _ hx hy => rw [add_div]; exact add_mem hx hy

theorem div_one_mem_of_mem_one (hRB : R ≤ B) : ∀ w ∈ (1 : Submodule R K), w / 1 ∈ B := by
  intro w hw
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hw
  rw [div_one]; exact hRB r.2

theorem div_pow_mem_of_mem_pow (hRB : R ≤ B) {N : Submodule R K} {η : K} (h : ∀ w ∈ N, w / η ∈ B) : ∀ n : ℕ, ∀ w ∈ N ^ n, w / η ^ n ∈ B
  | 0 => by rw [pow_zero, pow_zero]; exact div_one_mem_of_mem_one hRB
  | n + 1 => by rw [pow_succ, pow_succ]; exact div_mul_mem_of_mem_mul (div_pow_mem_of_mem_pow hRB h n) h

theorem div_prod_mem_of_mem_prod (hRB : R ≤ B) {ι : Type} (s : Finset ι) {N : ι → Submodule R K} {η : ι → K} (h : ∀ i ∈ s, ∀ w ∈ N i, w / η i ∈ B) :
    ∀ w ∈ ∏ i ∈ s, N i, w / ∏ i ∈ s, η i ∈ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact div_one_mem_of_mem_one hRB
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact div_mul_mem_of_mem_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {X : DilatationContext g}

theorem div_hPlus_mem_of_mem_hPlusIdeal {D : MonomialData X.L} {h : X.L.FormField → X.L.FormField} {R B : Subalgebra X.L.valuation.integer X.L.FormField} (hRB : R ≤ B)
    (hg : ∀ k, ∀ H ∈ monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) R, H / h (D.generatorMonomial k) ∈ B) (k : Fin D.l) : ∀ w ∈ hPlusIdeal D R k, w / hPlus D h k ∈ B :=
  div_mul_mem_of_mem_mul (div_mul_mem_of_mem_mul (div_mem_of_mem_span hRB (hg k)) (div_mem_of_mem_span hRB (by
    rintro w rfl; rw [div_self (pow_ne_zero _ (uniformizerForm_ne_zero _))]; exact one_mem _)))
    (div_prod_mem_of_mem_prod hRB _ fun k' _ => div_pow_mem_of_mem_pow hRB (div_mem_of_mem_span hRB (hg k')) _)

theorem div_hMinus_mem_of_mem_hMinusIdeal {D : MonomialData X.L} {h : X.L.FormField → X.L.FormField} {R B : Subalgebra X.L.valuation.integer X.L.FormField} (hRB : R ≤ B)
    (hg : ∀ k, ∀ H ∈ monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) R, H / h (D.generatorMonomial k) ∈ B) (k : Fin D.l) : ∀ w ∈ hMinusIdeal D R k, w / hMinus D h k ∈ B :=
  div_mul_mem_of_mem_mul (div_mem_of_mem_span hRB (by
    rintro w rfl; rw [div_self (pow_ne_zero _ (uniformizerForm_ne_zero _))]; exact one_mem _))
    (div_prod_mem_of_mem_prod hRB _ fun k' _ => div_pow_mem_of_mem_pow hRB (div_mem_of_mem_span hRB (hg k')) _)

theorem finite_setOf_hPlus_hMinus_div (D : MonomialData X.L) {Hf : Set X.L.FormField} (hf : Hf.Finite) :
    {y : X.L.FormField | ∃ (h : X.L.FormField → X.L.FormField) (k : Fin D.l), (∀ x ∈ D.monomialList, h x ∈ Hf) ∧ (y = hPlus D h k / h (D.monomial (D.dominatingGenerator k)) ∨ y = hMinus D h k / h (D.monomial (D.dominatingGenerator k)))}.Finite := by
  have h1 : ({t : Fin D.l → X.L.FormField | ∀ k, t k ∈ Hf} ×ˢ (Hf ×ˢ (Set.univ : Set (Fin D.l)))).Finite :=
    (Set.Finite.pi' fun _ => hf).prod (hf.prod Set.finite_univ)
  refine ((h1.image fun p => p.1 p.2.2 * X.L.uniformizerForm ^ (-(D.constantCoeff p.2.2)).toNat * (∏ k', p.1 k' ^ (-(D.coefMatrix p.2.2 k')).toNat) / p.2.1).union
    (h1.image fun p => X.L.uniformizerForm ^ (D.constantCoeff p.2.2).toNat * (∏ k', p.1 k' ^ (D.coefMatrix p.2.2 k').toNat) / p.2.1)).subset ?_
  rintro y ⟨h, k, hh, hy | hy⟩
  · exact Or.inl ⟨(fun k' => h (D.generatorMonomial k'), h (D.monomial (D.dominatingGenerator k)), k), ⟨fun k' => hh _ (D.generatorMonomial_mem_monomials k'), hh _ (D.monomial_dominatingGenerator_mem_monomials k), trivial⟩, hy.symm⟩
  · exact Or.inr ⟨(fun k' => h (D.generatorMonomial k'), h (D.monomial (D.dominatingGenerator k)), k), ⟨fun k' => hh _ (D.generatorMonomial_mem_monomials k'), hh _ (D.monomial_dominatingGenerator_mem_monomials k), trivial⟩, hy.symm⟩

theorem mem_of_mem_span_of_subset {F : Type u} [Field F] [Algebra kk F] {R : Subalgebra kk F} {S : Set F} (hS : S ⊆ R) : ∀ y ∈ Submodule.span R S, y ∈ R := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 hx

theorem pullback_boundaryIdeal_subset [Desingularization.PerfectBaseField kk] {F : Type u} [Field F] [Algebra kk F] {j : ℕ} (F' : Desingularization.LogRegularModels.TorusInvariantPair kk F j) (T : Subalgebra kk F) : Desingularization.LogRegularModels.pullback F'.X F'.π T ⊆ T := by
  refine mem_of_mem_span_of_subset ?_
  rintro f ⟨R, hR, hdom, hf⟩
  obtain ⟨A, hA, hRA, hsub⟩ := (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.normalVarietyProperties kk).pt F'.var hR
  obtain ⟨S, -, hSA, -, hS⟩ := F'.idl A hA hsub
  rw [hS R hRA] at hf
  exact hdom.1 (mem_of_mem_span_of_subset (fun x hx => ((Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.subalgebraSpectrumProperties kk).spec_iff.1 hRA).2.1 (hSA hx)) f hf)

theorem exists_eq_unit_mul_monomial_of_mul_eq [Desingularization.PerfectBaseField kk] {F : Type u} [Field F] [Algebra kk F] {T : Subalgebra kk F} {πT : Desingularization.LogRegularModels.IdealSheaf kk F} (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint T) (C : Desingularization.LogRegularModels.LogCoordinates T (πT T))
    (hC : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) (hπ : πT T ⊆ T) {z b v : F} (hz : z ∈ T) (hb : b ∈ T) (hv : Desingularization.LogRegularModels.IsUnitIn T v) (m : Fin C.r → ℕ) (hzb : z * b = v * ∏ i, (C.e i : F) ^ m i) :
    ∃ ν : Fin C.r → ℕ, ∃ ū : F, Desingularization.LogRegularModels.IsUnitIn T ū ∧ z = ū * ∏ i, (C.e i : F) ^ ν i := by
  have hMonomialDivisorUnitMulMonomial := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.monomialDivisorUnitTimesMonomial kk
  have heT : ∀ i, (C.e i : F) ∈ T := by
    intro i
    have := prod_zpow_mem_of_mem_exponents C (a := Pi.single i 1) ((hC _).2 fun l => by
      by_cases h : l = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h])
    have e : ((∏ l, C.e l ^ (Pi.single i 1 : Fin C.r → ℤ) l : Fˣ) : F) = (C.e i : F) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · intro h; exact absurd (Finset.mem_univ i) h
    rwa [e] at this
  have hE0 : ∀ n : Fin C.r → ℕ, ∏ i, (C.e i : F) ^ n i ≠ 0 := fun n => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (Units.ne_zero _)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hzb
    exact mul_ne_zero hv.2.1 (hE0 m) hzb.symm
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C.bdry
  have ha₀0 := (hC a₀).1 ha₀Q
  have ha₀1 : ∀ i, 1 ≤ a₀ i := by
    intro i
    obtain ⟨n, hn⟩ := hord (Pi.single i 1) ((hC _).2 fun l => by
      by_cases h : l = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h])
    have h1 := (hC _).1 hn i
    rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul] at h1
    have h0 := ha₀0 i
    by_contra hc
    have : a₀ i = 0 := by omega
    rw [this, mul_zero] at h1
    omega
  have hm₀E : ((∏ i, C.e i ^ a₀ i : Fˣ) : F) = ∏ i, (C.e i : F) ^ (a₀ i).toNat := by
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, Int.toNat_of_nonneg (ha₀0 i)]
  have hN : ∃ t ∈ T, (∏ i, (C.e i : F) ^ (a₀ i).toNat) ^ (∑ i, m i) = t * z := by
    refine ⟨v⁻¹ * b * ∏ i, (C.e i : F) ^ ((a₀ i).toNat * (∑ i, m i) - m i), mul_mem (mul_mem hv.2.2 hb) (prod_mem fun i _ => pow_mem (heT i) _), ?_⟩
    have e1 : (∏ i, (C.e i : F) ^ (a₀ i).toNat) ^ (∑ i, m i) = (∏ i, (C.e i : F) ^ m i) * ∏ i, (C.e i : F) ^ ((a₀ i).toNat * (∑ i, m i) - m i) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add]
      congr 1
      have h1 : m i ≤ ∑ i, m i := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : 1 ≤ (a₀ i).toNat := by have := ha₀1 i; omega
      have h3 : ∑ i, m i ≤ (a₀ i).toNat * ∑ i, m i := Nat.le_mul_of_pos_left _ h2
      omega
    have e2 : ∏ i, (C.e i : F) ^ m i = v⁻¹ * (z * b) := by rw [hzb, inv_mul_cancel_left₀ hv.2.1]
    rw [e1, e2]; ring
  obtain ⟨t, ht, htz⟩ := hN
  have hzm : z ∈ Desingularization.LogRegularModels.monomials πT T := by
    refine ⟨hz, hz0, fun f hf => ?_⟩
    have hfT : f ∈ Desingularization.LogRegularModels.radical T (πT T) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
    rw [hrad] at hfT
    obtain ⟨hfm, n, hn⟩ := hfT
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hn
    refine ⟨hfm, n * ∑ i, m i, ?_⟩
    have hs' : (s : F) * ∏ i, (C.e i : F) ^ (a₀ i).toNat = f ^ n := by rw [← hm₀E, ← hs]; rfl
    have hc : (s : F) ^ (∑ i, m i) * t ∈ T := mul_mem (pow_mem s.2 _) ht
    have : f ^ (n * ∑ i, m i) = ((⟨_, hc⟩ : T) : F) * z := by
      show _ = (s : F) ^ (∑ i, m i) * t * z
      rw [pow_mul, ← hs', mul_pow, htz]; ring
    rw [this]
    exact Submodule.smul_mem _ (⟨_, hc⟩ : T) (Submodule.mem_span_singleton_self _)
  obtain ⟨a, haQ, hau⟩ := hMonomialDivisorUnitMulMonomial F _ T hpt C z hzm
  rw [laurentMonomial_eq_prod] at hau
  have ha0 := (hC a).1 haQ
  refine ⟨fun i => (a i).toNat, _, hau, ?_⟩
  have e : ∏ i, (C.e i : F) ^ (a i).toNat = ∏ i, (C.e i : F) ^ a i :=
    Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, Int.toNat_of_nonneg (ha0 i)]
  rw [e, div_mul_cancel₀]
  exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (Units.ne_zero _)

theorem existsBoundedMonomialResidues_of_artinRees [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hK : ArtinReesHIdealProducts g) (hBd : BoundedDivisibilityOrder kk) : ExistsBoundedMonomialResidues g := by
  intro X D hD hX Hf hHf s d hs
  have hρ := hX.res
  obtain ⟨c, hc⟩ := hK X D hD hX s d hs
  obtain ⟨hvar, -⟩ := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.normalizedBlowupIsVariety kk X.K' X.A.j X.F' X.F'.X X.a X.F'.var X.F'.inv hX.st.1.1 hX.st.1.2.1
  have exM : ∀ y : X.L.FormField, ∃ My : ℕ, ∀ z : X.K', X.IsLiftOf y z → z ≠ 0 → ∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup X.F'.X X.a, ∀ e ∈ Desingularization.LogRegularModels.nonUnits T, e ≠ 0 → ∀ n : ℕ, z / e ^ n ∈ T → n ≤ My := by
    intro y
    by_cases h : ∃ z : X.K', X.IsLiftOf y z ∧ z ≠ 0
    · obtain ⟨z, hl, hz⟩ := h
      obtain ⟨My, hMy⟩ := hBd X.K' _ hvar z hz
      exact ⟨My, fun z' hl' _ => by rw [lift_unique hl' hl]; exact hMy⟩
    · exact ⟨0, fun z hl hz => absurd ⟨z, hl, hz⟩ h⟩
  choose Mf hMf using exM
  obtain ⟨M, hM⟩ := ((finite_setOf_hPlus_hMinus_div D hHf.1).image Mf).bddAbove
  refine ⟨M, fun P h1 h2 hP M₁ co h c1 c2 k H hH => ?_⟩
  have hRB : P.R ≤ P.centerDilatedAlgebra := (le_adjoin _ _).trans ((le_adjoin _ _).trans (le_centerOn _ _))
  have hh0 : ∀ k, h (D.generatorMonomial k) ≠ 0 := fun k h0 => (c2.unit _ (D.generatorMonomial_mem_monomials k)).2.1 (by rw [h0, zero_div])
  have hs0 : h (D.monomial (D.dominatingGenerator k)) ≠ 0 := fun h0 => (c2.unit _ (D.monomial_dominatingGenerator_mem_monomials k)).2.1 (by rw [h0, zero_div])
  have hhm : ∀ k, h (D.generatorMonomial k) ∈ monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) P.R := fun k => (c2.mem _ (D.generatorMonomial_mem_monomials k)).2
  have hg : ∀ k, ∀ H ∈ monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) P.R, H / h (D.generatorMonomial k) ∈ P.centerDilatedAlgebra := fun k => c2.gen _ (D.generatorMonomial_mem_monomials k)
  have hj : P.j ∈ X.baseIdeal s d P.R := by
    have := hP.jmem
    rw [← h1, ← h2]; exact this
  have hkey := hc k P.R hP.memY (hP.dom.1.trans hP.le) P.j hj _ (c2.mem _ (D.monomial_dominatingGenerator_mem_monomials k)).2
  have hH0 : H ≠ 0 := by rcases hH with rfl | rfl; exacts [hPlus_ne_zero hh0 k, hMinus_ne_zero hh0 k]
  have hy : H / h (D.monomial (D.dominatingGenerator k)) ∈ P.centerDilatedAlgebra := by
    rcases hH with rfl | rfl
    exacts [c2.gen _ (D.monomial_dominatingGenerator_mem_monomials k) _ (hPlus_mem_monomialMultipleIdeal hD hhm k), c2.gen _ (D.monomial_dominatingGenerator_mem_monomials k) _ (hMinus_mem_monomialMultipleIdeal hD hhm k)]
  have hξ := hX.isLocalSubalgebra_centerAlgebra
  have hIh : ∀ w ∈ Submodule.span P.R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ P.R) * Submodule.span P.R (monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) P.R), w / h (D.monomial (D.dominatingGenerator k)) ∈ P.centerDilatedAlgebra ∧ w / h (D.monomial (D.dominatingGenerator k)) ∈ nonunitsIn X.ξ := by
    intro w hw
    induction hw using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have h3 : b / h (D.monomial (D.dominatingGenerator k)) ∈ P.centerDilatedAlgebra := div_mem_of_mem_span hRB (c2.gen _ (D.monomial_dominatingGenerator_mem_monomials k)) b hb
      have h4 : a ∈ nonunitsIn X.ξ := mem_nonunitsIn_of_mem_span hξ hP.point_le_centerAlgebra hP.generators_subset_nonunitsIn ha
      have h5 : a ∈ P.R := mem_subalgebra_of_mem_span_of_subset (by intro x hx; exact hx.1) ha
      rw [mul_div_assoc, mul_comm]
      exact ⟨mul_mem h3 (hRB h5), mul_mem_nonunitsIn hξ (hP.centerDilatedAlgebra_le_centerAlgebra h3) h4⟩
    | add x _ y _ hx hy => rw [add_div]; exact ⟨add_mem hx.1 hy.1, add_mem_nonunitsIn hξ hx.2 hy.2⟩
  obtain ⟨b, hb, p, hp, hpn, hyb⟩ : ∃ b ∈ P.centerDilatedAlgebra, ∃ p ∈ P.centerDilatedAlgebra, p ∈ nonunitsIn X.ξ ∧ H / h (D.monomial (D.dominatingGenerator k)) * b = P.j ^ c - p := by
    have aux : ∀ t w : X.L.FormField, t + w = P.j ^ c * h (D.monomial (D.dominatingGenerator k)) → H / h (D.monomial (D.dominatingGenerator k)) * (t / H) = P.j ^ c - w / h (D.monomial (D.dominatingGenerator k)) := by
      intro t w htw
      have : t = P.j ^ c * h (D.monomial (D.dominatingGenerator k)) - w := by rw [← htw]; ring
      rw [this]; field_simp
    rcases hH with rfl | rfl
    · obtain ⟨t, ht, w, hw, htw⟩ := Submodule.mem_sup.1 hkey.1
      exact ⟨_, div_hPlus_mem_of_mem_hPlusIdeal hRB hg k _ ht, _, (hIh w hw).1, (hIh w hw).2, aux t w htw⟩
    · obtain ⟨t, ht, w, hw, htw⟩ := Submodule.mem_sup.1 hkey.2
      exact ⟨_, div_hMinus_mem_of_mem_hMinusIdeal hRB hg k _ ht, _, (hIh w hw).1, (hIh w hw).2, aux t w htw⟩
  have hyZ : H / h (D.monomial (D.dominatingGenerator k)) ∈ {y : X.L.FormField | ∃ (h : X.L.FormField → X.L.FormField) (k : Fin D.l), (∀ x ∈ D.monomialList, h x ∈ Hf) ∧
      (y = hPlus D h k / h (D.monomial (D.dominatingGenerator k)) ∨ y = hMinus D h k / h (D.monomial (D.dominatingGenerator k)))} := by
    refine ⟨h, k, fun x hx => (c2.mem x hx).1, ?_⟩
    rcases hH with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  have he0 : ∀ i, co.e i ≠ 0 := fun i => (c1.e_lift i).2.ne_zero (Units.ne_zero _)
  have hE0 : (co.monomial fun i => (co.μ i : ℤ)) ≠ 0 := co.boundaryMonomial_ne_zero he0 _
  have hv := c1.j_eq
  have hly := lift_residue (hP.centerDilatedAlgebra_le_centerAlgebra hy)
  have hlb := lift_residue (hP.centerDilatedAlgebra_le_centerAlgebra hb)
  have hlv := lift_residue (hP.centerDilatedAlgebra_le_centerAlgebra hv.1)
  have hlvi := lift_residue (hP.centerDilatedAlgebra_le_centerAlgebra hv.2.2)
  have hT : ∀ {f : X.L.FormField} (hf : f ∈ P.centerDilatedAlgebra), X.ρ ⟨f, hP.centerDilatedAlgebra_le_centerAlgebra hf⟩ ∈ P.residueImage := fun {f} hf => Algebra.subset_adjoin ⟨⟨f, hP.centerDilatedAlgebra_le_centerAlgebra hf⟩, hf, rfl⟩
  have hvU : Desingularization.LogRegularModels.IsUnitIn P.residueImage (X.ρ ⟨_, hP.centerDilatedAlgebra_le_centerAlgebra hv.1⟩ ^ c) := by
    have h3 : X.ρ ⟨_, hP.centerDilatedAlgebra_le_centerAlgebra hv.1⟩ * X.ρ ⟨_, hP.centerDilatedAlgebra_le_centerAlgebra hv.2.2⟩ = 1 := by
      have := lift_mul hlv hlvi
      rw [mul_inv_cancel₀ hv.2.1] at this
      exact lift_unique this lift_one
    have h4 : X.ρ ⟨_, hP.centerDilatedAlgebra_le_centerAlgebra hv.1⟩ ≠ 0 := left_ne_zero_of_mul_eq_one h3
    refine ⟨pow_mem (hT hv.1) c, pow_ne_zero c h4, ?_⟩
    rw [← inv_pow, ← eq_inv_of_mul_eq_one_right h3]
    exact pow_mem (hT hv.2.2) c
  have hem : (co.monomial fun i => (co.μ i : ℤ)) = ∏ i, co.e i ^ co.μ i := by
    unfold LogCoordChoice.monomial; exact Finset.prod_congr rfl fun i _ => zpow_natCast _ _
  have hzb : X.ρ ⟨_, hP.centerDilatedAlgebra_le_centerAlgebra hy⟩ * X.ρ ⟨_, hP.centerDilatedAlgebra_le_centerAlgebra hb⟩ = X.ρ ⟨_, hP.centerDilatedAlgebra_le_centerAlgebra hv.1⟩ ^ c * ∏ i, (co.C.e i : X.K') ^ (c * co.μ i) := by
    have l1 := lift_mul hly hlb
    have l2 : X.IsLiftOf ((P.j / co.monomial fun i => (co.μ i : ℤ)) ^ c * ∏ i, co.e i ^ (c * co.μ i)) (X.ρ ⟨_, hP.centerDilatedAlgebra_le_centerAlgebra hv.1⟩ ^ c * ∏ i, (co.C.e i : X.K') ^ (c * co.μ i)) :=
      lift_mul (lift_pow hlv c) (lift_prod _ fun i _ => lift_pow (c1.e_lift i).2 _)
    have e : P.j ^ c = (P.j / co.monomial fun i => (co.μ i : ℤ)) ^ c * ∏ i, co.e i ^ (c * co.μ i) := by
      have e1 : ∏ i, co.e i ^ (c * co.μ i) = (co.monomial fun i => (co.μ i : ℤ)) ^ c := by
        rw [hem, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, pow_mul]
      rw [e1, ← mul_pow, div_mul_cancel₀ _ hE0]
    rw [hyb] at l1
    have l3 := lift_add l1 ((lift_zero_iff_mem_nonunitsIn hρ).2 hpn)
    rw [sub_add_cancel, add_zero, e] at l3
    exact lift_unique l3 l2
  obtain ⟨ν, ū, hū, hzν⟩ := exists_eq_unit_mul_monomial_of_mul_eq (πT := Desingularization.LogRegularModels.pullback X.F'.X X.F'.π) (isPoint_of_mem_normalizedBlowup hX c1.T_mem) co.C c1.snc (pullback_boundaryIdeal_subset X.F' P.residueImage) (hT hy) (hT hb) hvU _ hzb
  have heN : ∀ i, (co.C.e i : X.K') ∈ Desingularization.LogRegularModels.nonUnits P.residueImage := by
    intro i
    rw [co.C.maxl]
    refine Submodule.subset_span (Or.inl ⟨Pi.single i 1, (c1.snc _).2 fun l => ?_, fun h => ?_, ?_⟩)
    · by_cases h : l = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · have := congrFun h i; simp at this
    · rw [Finset.prod_eq_single i]
      · simp
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hz0 : X.ρ ⟨_, hP.centerDilatedAlgebra_le_centerAlgebra hy⟩ ≠ 0 := by
    rw [hzν]
    exact mul_ne_zero hū.2.1 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (Units.ne_zero _))
  refine ⟨ν, fun i => ?_, ū, hū, by rw [← hzν]; exact hly⟩
  refine (hMf _ _ hly hz0 P.residueImage c1.T_mem _ (heN i) (Units.ne_zero _) (ν i) ?_).trans (hM ⟨_, hyZ, rfl⟩)
  rw [hzν, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have e : ū * ((co.C.e i : X.K') ^ ν i * ∏ l ∈ Finset.univ.erase i, (co.C.e l : X.K') ^ ν l) / (co.C.e i : X.K') ^ ν i = ū * ∏ l ∈ Finset.univ.erase i, (co.C.e l : X.K') ^ ν l := by
    have := pow_ne_zero (ν i) (Units.ne_zero (co.C.e i))
    field_simp
  rw [e]
  exact mul_mem hū.1 (prod_mem fun l _ => pow_mem (heN l).1 _)

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
