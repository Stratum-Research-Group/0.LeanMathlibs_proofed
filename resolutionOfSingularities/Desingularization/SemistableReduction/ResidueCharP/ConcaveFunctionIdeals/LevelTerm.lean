import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitFaceAndNormalityDefs

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def levelUnitsSnocUniformizer (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) : Fin (r + 1) → L.FormFieldˣ :=
  Fin.snoc (α := fun _ => L.FormFieldˣ) e' (Units.mk0 L.uniformizerForm L.uniformizerForm_ne_zero)

noncomputable def levelTerm (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) (b : Fin (r + 1) → ℤ) : L.FormField :=
  ((∏ i, levelUnitsSnocUniformizer L e' i ^ b i : L.FormFieldˣ) : L.FormField)

theorem levelCoordsOfMemRange_eq_levelUnitsSnocUniformizer (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) :
    levelCoordsOfMemRange L e he = levelUnitsSnocUniformizer L (fun i => levelCoordsOfMemRange L e he (Fin.castSucc i)) := by
  funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [levelCoordsOfMemRange, levelUnitsSnocUniformizer]

theorem termOfMemRange_eq_formTerm (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (a : Fin (r + 1) → ℤ) :
    levelTermOfMemRange L e he a = levelTerm L (fun i => levelCoordsOfMemRange L e he (Fin.castSucc i)) a := by
  rw [levelTermOfMemRange, levelTerm, ← levelCoordsOfMemRange_eq_levelUnitsSnocUniformizer]

theorem levelTerm_eq_laurentMonomial_mul (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) (b : Fin (r + 1) → ℤ) :
    levelTerm L e' b = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' (fun i => b (Fin.castSucc i)) * L.uniformizerForm ^ b (Fin.last r) := by
  rw [levelTerm, Fin.prod_univ_castSucc, Units.val_mul, Units.val_zpow_eq_zpow_val]
  simp [levelUnitsSnocUniformizer, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]

theorem levelTerm_ne_zero (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) (b : Fin (r + 1) → ℤ) : levelTerm L e' b ≠ 0 := Units.ne_zero _

theorem levelTerm_zero (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) : levelTerm L e' 0 = 1 := by simp [levelTerm]

theorem levelTerm_add (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) (a b : Fin (r + 1) → ℤ) :
    levelTerm L e' (a + b) = levelTerm L e' a * levelTerm L e' b := by
  simp only [levelTerm, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem levelTerm_neg (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) (a : Fin (r + 1) → ℤ) :
    levelTerm L e' (-a) = (levelTerm L e' a)⁻¹ := by
  simp only [levelTerm, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val]

theorem levelTerm_sub (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) (a b : Fin (r + 1) → ℤ) :
    levelTerm L e' (a - b) = levelTerm L e' a / levelTerm L e' b := by
  rw [sub_eq_add_neg, levelTerm_add, levelTerm_neg, div_eq_mul_inv]

theorem levelTerm_single_last (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) (n : ℤ) :
    levelTerm L e' (Pi.single (Fin.last r) n) = L.uniformizerForm ^ n := by
  rw [levelTerm_eq_laurentMonomial_mul]; simp [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial, Fin.castSucc_ne_last]

theorem laurentMonomial_ne_zero {L : FunctionFieldForm g K} {r : ℕ} (e' : Fin r → L.FormFieldˣ) (a : Fin r → ℤ) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' a ≠ 0 := Units.ne_zero _

theorem laurentMonomial_add {L : FunctionFieldForm g K} {r : ℕ} (e' : Fin r → L.FormFieldˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' (a + b) = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' a * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' b := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem monomialTerm_eq_algebraMap_mul_laurentMonomial {L : FunctionFieldForm g K} {r : ℕ} (e' : Fin r → L.FormFieldˣ) (c : L.E) (a : Fin r → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e' (c, a) = algebraMap L.E L.FormField c * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' a := rfl

theorem algebraMap_ne_zero_of_ne_zero (L : FunctionFieldForm g K) {c : L.E} (hc : c ≠ 0) : algebraMap L.E L.FormField c ≠ 0 :=
  fun h => hc ((algebraMap L.E L.FormField).injective (by rw [h, map_zero]))

theorem monomialTerm_eq_algebraMap_mul_levelTerm (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) (c : L.E) (a : Fin r → ℤ) (n : ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e' (c, a) = algebraMap L.E L.FormField (c / L.subfieldUniformizer ^ n) * levelTerm L e' (Fin.snoc a n) := by
  have h0 : algebraMap L.E L.FormField L.subfieldUniformizer ≠ 0 := algebraMap_ne_zero_of_ne_zero L (subfieldUniformizer_ne_zero L)
  rw [levelTerm_eq_laurentMonomial_mul, monomialTerm_eq_algebraMap_mul_laurentMonomial, map_div₀, map_zpow₀, FunctionFieldFormOver.uniformizerForm]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  field_simp

theorem levelTerm_eq_monomialTerm (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) (b : Fin (r + 1) → ℤ) :
    levelTerm L e' b = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e' (L.subfieldUniformizer ^ b (Fin.last r), fun i => b (Fin.castSucc i)) := by
  rw [monomialTerm_eq_algebraMap_mul_levelTerm L e' _ _ (b (Fin.last r)), snoc_init_last_eq_self, div_self (zpow_ne_zero _ (subfieldUniformizer_ne_zero L)), map_one, one_mul]

theorem isUnitIn_one {L : FunctionFieldForm g K} (S : Subalgebra L.valuation.integer L.FormField) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (1 : L.FormField) :=
  ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩

theorem isUnitIn_div {L : FunctionFieldForm g K} {S : Subalgebra L.valuation.integer L.FormField} {a b : L.FormField} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S a) (hb : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S b) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (a / b) := by
  rw [div_eq_mul_inv]; exact isUnitIn_mul ha (isUnitIn_inv hb)

theorem uniformizerForm_mem (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ S := algebraMap_subfield_mem_subalgebra_formField L S (valuation_subfieldUniformizer_lt_one L).le

theorem isUnitIn_uniformizerForm_of_isUnitIn_zpow {L : FunctionFieldForm g K} {S : Subalgebra L.valuation.integer L.FormField} {n : ℤ} (hn : n ≠ 0) (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (L.uniformizerForm ^ n)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm := by
  have h0 : L.uniformizerForm ≠ 0 := L.uniformizerForm_ne_zero
  have key : ∀ k : ℕ, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (L.uniformizerForm ^ (k + 1)) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm := fun k hk => by
    refine ⟨uniformizerForm_mem L S, h0, ?_⟩
    have : L.uniformizerForm⁻¹ = L.uniformizerForm ^ k * (L.uniformizerForm ^ (k + 1))⁻¹ := by
      rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [this]; exact S.mul_mem (S.pow_mem (uniformizerForm_mem L S) k) hk.2.2
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) (by rintro rfl; simp at hn)
    exact key j (by rw [zpow_natCast] at h; exact h)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) (by rintro rfl; simp at hn)
    refine key j ?_
    have := isUnitIn_inv h
    rwa [zpow_neg, inv_inv, zpow_natCast] at this

theorem eq_zero_of_isUnitIn_uniformizerForm_zpow {L : FunctionFieldForm g K} {S : Subalgebra L.valuation.integer L.FormField} (hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) {n : ℤ}
    (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (L.uniformizerForm ^ n)) : n = 0 := by
  by_contra hn; exact hv.2 (isUnitIn_uniformizerForm_of_isUnitIn_zpow hn h)

theorem isUnitIn_uniformizerForm_zpow_of_isUnitIn_algebraMap {L : FunctionFieldForm g K} {S : Subalgebra L.valuation.integer L.FormField} {c : L.E} {n : ℤ} (hn : L.valuation c = L.valuation L.subfieldUniformizer ^ n)
    (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (algebraMap L.E L.FormField c)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (L.uniformizerForm ^ n) := by
  have h0 : algebraMap L.E L.FormField L.subfieldUniformizer ≠ 0 := algebraMap_ne_zero_of_ne_zero L (subfieldUniformizer_ne_zero L)
  have h1 := isUnitIn_algebraMap_div_uniformizer_zpow L S hn
  have : L.uniformizerForm ^ n = algebraMap L.E L.FormField c / algebraMap L.E L.FormField (c / L.subfieldUniformizer ^ n) := by
    have hc := h.2.1
    rw [map_div₀, map_zpow₀, FunctionFieldFormOver.uniformizerForm]; field_simp
  rw [this]; exact isUnitIn_div h h1

theorem valuation_eq_one_of_isUnitIn_algebraMap {L : FunctionFieldForm g K} {S : Subalgebra L.valuation.integer L.FormField} (hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) {c : L.E}
    (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (algebraMap L.E L.FormField c)) : L.valuation c = 1 := by
  have hc : c ≠ 0 := by rintro rfl; exact h.2.1 (map_zero _)
  obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow L hc
  rw [hn, eq_zero_of_isUnitIn_uniformizerForm_zpow hv (isUnitIn_uniformizerForm_zpow_of_isUnitIn_algebraMap hn h), zpow_zero]

def unitExponentSubgroup (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) (S : Subalgebra L.valuation.integer L.FormField) : AddSubgroup (Fin (r + 1) → ℤ) where
  carrier := {a | Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (levelTerm L e' a)}
  zero_mem' := by show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S _; rw [levelTerm_zero]; exact isUnitIn_one S
  add_mem' := by intro a b ha hb; show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S _; rw [levelTerm_add]; exact isUnitIn_mul ha hb
  neg_mem' := by intro a ha; show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S _; rw [levelTerm_neg]; exact isUnitIn_inv ha

section
variable (L : FunctionFieldForm g K) {r m c d : ℕ} (e' : Fin r → L.FormFieldˣ) {τ : Fin m → Fin r → ℤ} {t' : Fin m → Fin r → L.Eˣ}
  (ht : ∀ s i, L.valuation (t' s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i)
  {π₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {A : Subalgebra L.valuation.integer L.FormField} {ys : Fin c → L.FormField} {Ws : Fin d → L.FormField} {a₀ : L.E × (Fin r → ℤ)}
  (hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π₀ A e' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t') ys Ws a₀)

include ht in
theorem mem_polytopeMonoid_iff_mem_levelMonoid (a : Fin (r + 1) → ℤ) :
    (L.subfieldUniformizer ^ a (Fin.last r), fun i => a (Fin.castSucc i)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t' ↔ a ∈ levelMonoid τ := by
  rw [mem_polytopeMonoid_iff_snoc_mem_levelMonoid L ht (map_zpow₀ _ _ _), snoc_init_last_eq_self]

include ht hLC in
theorem mem_closure_of_isUnitIn_levelTerm (hCE : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ChartExponentMemUnitFaceGroup L.valuation) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A)
    {a : Fin (r + 1) → ℤ} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (levelTerm L e' a)) :
    a ∈ AddSubgroup.closure {b | b ∈ levelMonoid τ ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (levelTerm L e' b)} := by
  set G := AddSubgroup.closure {b | b ∈ levelMonoid τ ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (levelTerm L e' b)} with hG
  have hGU : G ≤ unitExponentSubgroup L e' S := (AddSubgroup.closure_le _).2 fun b hb => hb.2
  have h1 := hCE L.FormField π₀ A r c d e' _ ys Ws a₀ hLC S hS (L.subfieldUniformizer ^ a (Fin.last r), fun i => a (Fin.castSucc i))
    (zpow_ne_zero _ (subfieldUniformizer_ne_zero L)) (by rw [← levelTerm_eq_monomialTerm]; exact ha)
  have h2 : ∀ x ∈ AddSubgroup.closure {x | ∃ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t', b.1 ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e' b) ∧ x = b.2},
      ∃ n : ℤ, (Fin.snoc x n : Fin (r + 1) → ℤ) ∈ G := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨c₁, x₁⟩, hb, hb0, hbu, hxe⟩ := hx
      rw [show x = x₁ from hxe]
      obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow L (c := c₁) hb0
      refine ⟨n, AddSubgroup.subset_closure ⟨(mem_polytopeMonoid_iff_snoc_mem_levelMonoid L ht hn x₁).1 hb, ?_⟩⟩
      have h3 := monomialTerm_eq_algebraMap_mul_levelTerm L e' c₁ x₁ n
      have h4 := isUnitIn_algebraMap_div_uniformizer_zpow L S hn
      have : levelTerm L e' (Fin.snoc x₁ n) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e' (c₁, x₁) / algebraMap L.E L.FormField (c₁ / L.subfieldUniformizer ^ n) := by
        rw [h3, mul_div_cancel_left₀ _ h4.2.1]
      rw [this]; exact isUnitIn_div hbu h4
    | zero =>
      refine ⟨0, ?_⟩
      have : (Fin.snoc (0 : Fin r → ℤ) (0 : ℤ) : Fin (r + 1) → ℤ) = 0 := by
        funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
      rw [this]; exact G.zero_mem
    | add x y _ _ hx hy =>
      obtain ⟨n, hn⟩ := hx; obtain ⟨n', hn'⟩ := hy
      refine ⟨n + n', ?_⟩
      have : (Fin.snoc (x + y) (n + n') : Fin (r + 1) → ℤ) = Fin.snoc x n + Fin.snoc y n' := by
        funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
      rw [this]; exact G.add_mem hn hn'
    | neg x _ hx =>
      obtain ⟨n, hn⟩ := hx
      refine ⟨-n, ?_⟩
      have : (Fin.snoc (-x) (-n) : Fin (r + 1) → ℤ) = -Fin.snoc x n := by
        funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
      rw [this]; exact G.neg_mem hn
  obtain ⟨n, hn⟩ := h2 _ h1
  have h5 : a = Fin.snoc (fun i => a (Fin.castSucc i)) n + Pi.single (Fin.last r) (a (Fin.last r) - n) := by
    funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.castSucc_ne_last]
  have h6 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (L.uniformizerForm ^ (a (Fin.last r) - n)) := by
    rw [← levelTerm_single_last L e']
    have : (Pi.single (Fin.last r) (a (Fin.last r) - n) : Fin (r + 1) → ℤ) = a - Fin.snoc (fun i => a (Fin.castSucc i)) n := by
      funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.castSucc_ne_last]
    rw [this]
    exact (unitExponentSubgroup L e' S).sub_mem ha (hGU hn)
  rw [h5]
  refine G.add_mem hn ?_
  by_cases h0 : a (Fin.last r) - n = 0
  · rw [h0, Pi.single_zero]; exact G.zero_mem
  · have h7 : (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) ∈ G :=
      AddSubgroup.subset_closure ⟨single_last_mem_levelMonoid τ, by rw [levelTerm_single_last, zpow_one]; exact isUnitIn_uniformizerForm_of_isUnitIn_zpow h0 h6⟩
    have h8 : (Pi.single (Fin.last r) (a (Fin.last r) - n) : Fin (r + 1) → ℤ) = (a (Fin.last r) - n) • Pi.single (Fin.last r) 1 := by
      rw [← Pi.single_smul]; simp
    rw [h8]; exact G.zsmul_mem h7 _

include ht hLC in
theorem exists_logCoordinates_levelTerm (hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood L.valuation) (hCE : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ChartExponentMemUnitFaceGroup L.valuation) {S : Subalgebra L.valuation.integer L.FormField}
    (hS : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) (hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    ∃ (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates S (π₀ S)) (τ'' : Fin C.m → Fin C.r → ℤ) (φ : (Fin (r + 1) → ℤ) →+ (Fin (C.r + 1) → ℤ)),
      (∀ s i, L.valuation (C.t s i : L.E) = L.valuation L.subfieldUniformizer ^ τ'' s i) ∧ Function.Surjective φ ∧
      φ (Pi.single (Fin.last r) 1) = Pi.single (Fin.last C.r) 1 ∧
      (∀ b, b ∈ levelMonoid τ'' ↔ b ∈ (levelMonoid τ).map φ) ∧
      (∀ a, φ a = 0 ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (levelTerm L e' a)) ∧
      (∀ a, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (levelTerm L e' a / levelTerm L C.e (φ a))) := by
  obtain ⟨C, φ₀, hs, c2, c3, c4, -, c6, -⟩ := hCG L.FormField π₀ A r c d e' _ ys Ws a₀ hLC S hS
  choose τ'' hτ'' using fun s i => exists_valuation_eq_uniformizer_zpow L (c := (C.t s i : L.E)) (C.t s i).ne_zero
  choose cc hcc0 hccu using c6
  choose ν hν using fun a => exists_valuation_eq_uniformizer_zpow L (hcc0 a)
  have hp0 : L.uniformizerForm ≠ 0 := L.uniformizerForm_ne_zero
  have huniq : ∀ (a : Fin r → ℤ) (c₁ : L.E) (n : ℤ), c₁ ≠ 0 → L.valuation c₁ = L.valuation L.subfieldUniformizer ^ n →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' a / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (c₁, φ₀ a)) → n = ν a := by
    intro a c₁ n hc₁ hn hu
    have h1 := isUnitIn_div (hccu a) hu
    have h2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' a / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (cc a, φ₀ a) / (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' a / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (c₁, φ₀ a)) =
        algebraMap L.E L.FormField (c₁ / cc a) := by
      have e1 := laurentMonomial_ne_zero e' a
      have e2 := laurentMonomial_ne_zero C.e (φ₀ a)
      have e3 := algebraMap_ne_zero_of_ne_zero L hc₁
      have e4 := algebraMap_ne_zero_of_ne_zero L (hcc0 a)
      rw [monomialTerm_eq_algebraMap_mul_laurentMonomial, monomialTerm_eq_algebraMap_mul_laurentMonomial, map_div₀]; field_simp
    rw [h2] at h1
    have h3 := valuation_eq_one_of_isUnitIn_algebraMap hv h1
    rw [map_div₀, hn, hν a, div_eq_one_iff_eq (zpow_ne_zero _ (valuation_subfieldUniformizer_pos L).ne')] at h3
    exact eq_of_valuation_uniformizer_zpow_eq L h3
  have hνadd : ∀ a b, ν (a + b) = ν a + ν b := by
    intro a b
    refine (huniq (a + b) (cc a * cc b) (ν a + ν b) (mul_ne_zero (hcc0 a) (hcc0 b)) ?_ ?_).symm
    · rw [map_mul, hν a, hν b, zpow_add₀ (valuation_subfieldUniformizer_pos L).ne']
    · have h1 := isUnitIn_mul (hccu a) (hccu b)
      have h2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' (a + b) / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (cc a * cc b, φ₀ (a + b)) =
          Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' a / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (cc a, φ₀ a) * (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' b / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (cc b, φ₀ b)) := by
        rw [monomialTerm_eq_algebraMap_mul_laurentMonomial, monomialTerm_eq_algebraMap_mul_laurentMonomial, monomialTerm_eq_algebraMap_mul_laurentMonomial, map_add, laurentMonomial_add, laurentMonomial_add, map_mul, div_mul_div_comm]
        congr 1; ring
      rw [h2]; exact h1
  have hν0 : ν 0 = 0 := by have := hνadd 0 0; rw [add_zero] at this; omega
  let φ : (Fin (r + 1) → ℤ) →+ (Fin (C.r + 1) → ℤ) := AddMonoidHom.mk'
    (fun a => Fin.snoc (α := fun _ => ℤ) (φ₀ fun i => a (Fin.castSucc i)) (a (Fin.last r) + ν fun i => a (Fin.castSucc i)))
    (by
      intro a b
      show (Fin.snoc (α := fun _ => ℤ) (φ₀ ((fun i : Fin r => a (Fin.castSucc i)) + fun i => b (Fin.castSucc i)))
        (a (Fin.last r) + b (Fin.last r) + ν ((fun i : Fin r => a (Fin.castSucc i)) + fun i => b (Fin.castSucc i)))) = _
      rw [map_add, hνadd]
      funext j; refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last, Pi.add_apply]; ring
      · simp only [Fin.snoc_castSucc, Pi.add_apply])
  have hφc : ∀ a, (fun i => φ a (Fin.castSucc i)) = φ₀ fun i => a (Fin.castSucc i) := fun a => by
    funext i; simp [φ]
  have hφl : ∀ a, φ a (Fin.last C.r) = a (Fin.last r) + ν fun i => a (Fin.castSucc i) := fun a => by simp [φ]
  have hsurj : Function.Surjective φ := by
    intro b
    obtain ⟨x, hx⟩ := hs fun i => b (Fin.castSucc i)
    refine ⟨Fin.snoc x (b (Fin.last C.r) - ν x), ?_⟩
    funext j; refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hφl]; simp
    · have := congrFun (hφc (Fin.snoc x (b (Fin.last C.r) - ν x))) i
      simp only [Fin.snoc_castSucc] at this
      rw [this, hx]
  have hU : ∀ a, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (levelTerm L e' a / levelTerm L C.e (φ a)) := by
    intro a
    obtain ⟨x, hx⟩ : ∃ x : Fin r → ℤ, x = fun i => a (Fin.castSucc i) := ⟨_, rfl⟩
    have h1 := isUnitIn_mul (hccu x) (isUnitIn_algebraMap_div_uniformizer_zpow L S (hν x))
    have h2 : levelTerm L e' a / levelTerm L C.e (φ a) =
        Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e' x / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (cc x, φ₀ x) * algebraMap L.E L.FormField (cc x / L.subfieldUniformizer ^ ν x) := by
      have e2 := laurentMonomial_ne_zero C.e (φ₀ x)
      have e4 := algebraMap_ne_zero_of_ne_zero L (hcc0 x)
      have e5 : algebraMap L.E L.FormField L.subfieldUniformizer ≠ 0 := algebraMap_ne_zero_of_ne_zero L (subfieldUniformizer_ne_zero L)
      rw [levelTerm_eq_laurentMonomial_mul, levelTerm_eq_laurentMonomial_mul, hφc, hφl, ← hx, monomialTerm_eq_algebraMap_mul_laurentMonomial, map_div₀, map_zpow₀, FunctionFieldFormOver.uniformizerForm, zpow_add₀ e5]
      field_simp
    rw [h2]; exact h1
  have hinj : ∀ b, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (levelTerm L C.e b) → b = 0 := by
    intro b hb
    obtain ⟨a, rfl⟩ := hsurj b
    have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (levelTerm L e' a) := by
      have := isUnitIn_mul (hU a) hb
      rwa [div_mul_cancel₀ _ (levelTerm_ne_zero L C.e _)] at this
    have h2 := hCE L.FormField π₀ A r c d e' _ ys Ws a₀ hLC S hS (L.subfieldUniformizer ^ a (Fin.last r), fun i => a (Fin.castSucc i))
      (zpow_ne_zero _ (subfieldUniformizer_ne_zero L)) (by rw [← levelTerm_eq_monomialTerm]; exact h1)
    have h3 : AddSubgroup.closure {x | ∃ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t', b.1 ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e' b) ∧ x = b.2} ≤ φ₀.ker := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro x ⟨q, hq, hq0, hqu, rfl⟩
      exact c4 q hq hq0 hqu
    have h4 : φ₀ (fun i => a (Fin.castSucc i)) = 0 := h3 h2
    have h5 : φ a = Pi.single (Fin.last C.r) (φ a (Fin.last C.r)) := by
      funext j; refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · have := congrFun (hφc a) i
        rw [h4] at this
        simp [Fin.castSucc_ne_last, this]
    rw [h5, levelTerm_single_last] at hb
    rw [h5, eq_zero_of_isUnitIn_uniformizerForm_zpow hv hb, Pi.single_zero]
  have hinj2 : ∀ b b', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (levelTerm L C.e b / levelTerm L C.e b') → b = b' := fun b b' h =>
    sub_eq_zero.1 (hinj _ (by rw [levelTerm_sub]; exact h))
  refine ⟨C, τ'', φ, hτ'', hsurj, ?_, ?_, ?_, hU⟩
  · funext j; refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hφl]
      have : (fun i : Fin r => (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) (Fin.castSucc i)) = 0 := by
        funext i; simp [Fin.castSucc_ne_last]
      rw [this, hν0]; simp
    · have h1 := congrFun (hφc (Pi.single (Fin.last r) 1)) i
      have : (fun i : Fin r => (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) (Fin.castSucc i)) = 0 := by
        funext i; simp [Fin.castSucc_ne_last]
      rw [this, map_zero] at h1
      simp [Fin.castSucc_ne_last, h1]
  · intro b
    constructor
    · intro hb
      obtain ⟨⟨c₁, x₁⟩, hq, ⟨c₂, x₂⟩, hf, hq0, hf0, hfu, hu⟩ := c3 _ ((mem_polytopeMonoid_iff_mem_levelMonoid L hτ'' b).2 hb) (zpow_ne_zero _ (subfieldUniformizer_ne_zero L))
      rw [← levelTerm_eq_monomialTerm] at hu
      obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow L (c := c₁) hq0
      refine ⟨Fin.snoc x₁ n, (mem_polytopeMonoid_iff_snoc_mem_levelMonoid L ht hn x₁).1 hq, (hinj2 _ _ ?_).symm⟩
      have h1 := monomialTerm_eq_algebraMap_mul_levelTerm L e' c₁ x₁ n
      have h2 := isUnitIn_algebraMap_div_uniformizer_zpow L S hn
      have h3 := hU (Fin.snoc x₁ n)
      have h4 : levelTerm L C.e b / levelTerm L C.e (φ (Fin.snoc x₁ n)) =
          levelTerm L C.e b * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e' (c₂, x₂) / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e' (c₁, x₁) * algebraMap L.E L.FormField (c₁ / L.subfieldUniformizer ^ n) *
            (levelTerm L e' (Fin.snoc x₁ n) / levelTerm L C.e (φ (Fin.snoc x₁ n))) / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e' (c₂, x₂) := by
        have e1 := levelTerm_ne_zero L e' (Fin.snoc x₁ n)
        have e2 := levelTerm_ne_zero L C.e (φ (Fin.snoc x₁ n))
        have e3 := h2.2.1
        have e4 := hfu.2.1
        rw [h1]; field_simp
      rw [h4]; exact isUnitIn_div (isUnitIn_mul (isUnitIn_mul hu h2) h3) hfu
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨⟨c₁, x₁⟩, hq', hq0, hqe, hu⟩ := c2 _ ((mem_polytopeMonoid_iff_mem_levelMonoid L ht a).2 ha) (zpow_ne_zero _ (subfieldUniformizer_ne_zero L))
      rw [← levelTerm_eq_monomialTerm] at hu
      obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow L (c := c₁) hq0
      have h0 : (Fin.snoc x₁ n : Fin (C.r + 1) → ℤ) ∈ levelMonoid τ'' := (mem_polytopeMonoid_iff_snoc_mem_levelMonoid L hτ'' hn x₁).1 hq'
      have h1 := monomialTerm_eq_algebraMap_mul_levelTerm L C.e c₁ x₁ n
      have h2 := isUnitIn_algebraMap_div_uniformizer_zpow L S hn
      have h3 := hU a
      have h4 : levelTerm L C.e (φ a) / levelTerm L C.e (Fin.snoc x₁ n) =
          levelTerm L e' a / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (c₁, x₁) * algebraMap L.E L.FormField (c₁ / L.subfieldUniformizer ^ n) / (levelTerm L e' a / levelTerm L C.e (φ a)) := by
        have e1 := levelTerm_ne_zero L e' a
        have e2 := levelTerm_ne_zero L C.e (φ a)
        have e3 := h2.2.1
        have e4 := levelTerm_ne_zero L C.e (Fin.snoc x₁ n)
        rw [h1]; field_simp
      have h5 : φ a = Fin.snoc x₁ n := hinj2 _ _ (by rw [h4]; exact isUnitIn_div (isUnitIn_mul hu h2) h3)
      rw [h5]; exact h0
  · intro a
    constructor
    · intro h
      have := hU a
      rwa [h, levelTerm_zero, div_one] at this
    · intro h
      refine hinj _ ?_
      have := isUnitIn_div h (hU a)
      rwa [div_div_cancel₀ (levelTerm_ne_zero L e' a)] at this

end

section
variable (L : FunctionFieldForm g K) {r m c d : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) {τ : Fin m → Fin r → ℤ} {t' : Fin m → Fin r → L.Eˣ}
  (ht : ∀ s i, L.valuation (t' s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i)
  {π₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {A : Subalgebra L.valuation.integer L.FormField} {ys : Fin c → L.FormField} {Ws : Fin d → L.FormField} {a₀ : L.E × (Fin r → ℤ)}
  (hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π₀ A (fun i => levelCoordsOfMemRange L e he (Fin.castSucc i)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t') ys Ws a₀)

include ht hLC in
theorem exists_logCoordinates_termOfMemRange (hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood L.valuation) (hCE : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ChartExponentMemUnitFaceGroup L.valuation) {S : Subalgebra L.valuation.integer L.FormField}
    (hS : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) (hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    ∃ (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates S (π₀ S)) (τ'' : Fin C.m → Fin C.r → ℤ) (φ : (Fin (r + 1) → ℤ) →+ (Fin (C.r + 1) → ℤ)),
      (∀ s i, L.valuation (C.t s i : L.E) = L.valuation L.subfieldUniformizer ^ τ'' s i) ∧ Function.Surjective φ ∧
      φ (Pi.single (Fin.last r) 1) = Pi.single (Fin.last C.r) 1 ∧
      (∀ b, b ∈ levelMonoid τ'' ↔ b ∈ (levelMonoid τ).map φ) ∧
      (∀ a ∈ levelMonoid τ, φ a = 0 ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (levelTermOfMemRange L e he a)) ∧
      (∀ a, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (levelTermOfMemRange L e he a / levelTerm L C.e (φ a))) := by
  obtain ⟨C, τ'', φ, h1, h2, h3, h4, h5, h6⟩ := exists_logCoordinates_levelTerm L _ ht hLC hCG hCE hS hv
  exact ⟨C, τ'', φ, h1, h2, h3, h4, fun a _ => by rw [termOfMemRange_eq_formTerm]; exact h5 a, fun a => by rw [termOfMemRange_eq_formTerm]; exact h6 a⟩

end

end
end Desingularization.SemistableReduction.LevelIdeals
