import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelMonoid
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.UniformizerForm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable abbrev levelTermOfMemRange (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (a : Fin (r + 1) → ℤ) : L.FormField :=
  ((∏ i, levelCoordsOfMemRange L e he i ^ a i : L.FormFieldˣ) : L.FormField)

theorem subfieldUniformizer_ne_zero (L : FunctionFieldForm g K) : L.subfieldUniformizer ≠ 0 := fun h => L.ne (congrArg Subtype.val h)

theorem valuation_subfieldUniformizer_pos (L : FunctionFieldForm g K) : 0 < L.valuation L.subfieldUniformizer := by
  rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact subfieldUniformizer_ne_zero L

theorem valuation_subfieldUniformizer_lt_one (L : FunctionFieldForm g K) : L.valuation L.subfieldUniformizer < 1 := L.lt

theorem exists_valuation_eq_uniformizer_zpow (L : FunctionFieldForm g K) {c : L.E} (hc : c ≠ 0) : ∃ n : ℤ, L.valuation c = L.valuation L.subfieldUniformizer ^ n :=
  DiscreteSubfield.exists_valuation_eq_zpow L.toDiscreteSubfieldOver c.2 (fun h => hc (Subtype.ext h))

theorem eq_of_valuation_uniformizer_zpow_eq (L : FunctionFieldForm g K) {n n' : ℤ} (h : L.valuation L.subfieldUniformizer ^ n = L.valuation L.subfieldUniformizer ^ n') : n = n' :=
  zpow_right_injective₀ (valuation_subfieldUniformizer_pos L) (valuation_subfieldUniformizer_lt_one L).ne h

theorem algebraMap_subfield_mem_subalgebra_formField (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {c : L.E} (hc : L.valuation c ≤ 1) : algebraMap L.E L.FormField c ∈ S :=
  S.algebraMap_mem (⟨c, hc⟩ : L.valuation.integer)

theorem isUnitIn_algebraMap_of_valuation_eq_one (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {c : L.E} (hc : L.valuation c = 1) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (algebraMap L.E L.FormField c) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  refine ⟨algebraMap_subfield_mem_subalgebra_formField L S hc.le, fun h => hc0 ((algebraMap L.E L.FormField).injective (by rw [h, map_zero])), ?_⟩
  rw [← map_inv₀]
  exact algebraMap_subfield_mem_subalgebra_formField L S (by rw [map_inv₀, hc, inv_one])

noncomputable def standardVertices (L : FunctionFieldForm g K) {r m : ℕ} (τ : Fin m → Fin r → ℤ) : Fin m → Fin r → L.Eˣ :=
  fun s i => Units.mk0 L.subfieldUniformizer (subfieldUniformizer_ne_zero L) ^ τ s i

theorem valuation_standardVertices (L : FunctionFieldForm g K) {r m : ℕ} (τ : Fin m → Fin r → ℤ) (s : Fin m) (i : Fin r) :
    L.valuation (standardVertices L τ s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i := by
  simp [standardVertices, Units.val_zpow_eq_zpow_val]

theorem valuation_mul_prod_eq_levelForm (L : FunctionFieldForm g K) {r m : ℕ} {τ : Fin m → Fin r → ℤ} {t' : Fin m → Fin r → L.Eˣ}
    (ht : ∀ s i, L.valuation (t' s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i) {c : L.E} {n : ℤ} (hn : L.valuation c = L.valuation L.subfieldUniformizer ^ n) (a : Fin r → ℤ) (s : Fin m) :
    L.valuation (c * ((∏ i, t' s i ^ a i : L.Eˣ) : L.E)) = L.valuation L.subfieldUniformizer ^ levelForm τ s (Fin.snoc a n : Fin (r + 1) → ℤ) := by
  have h0 : L.valuation L.subfieldUniformizer ≠ 0 := (valuation_subfieldUniformizer_pos L).ne'
  rw [map_mul, hn, Units.coe_prod, map_prod]
  simp_rw [Units.val_zpow_eq_zpow_val, map_zpow₀, ht, ← zpow_mul]
  rw [prod_zpow_eq_zpow_sum_of_ne_zero _ h0, ← zpow_add₀ h0, levelForm]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem mem_polytopeMonoid_iff_snoc_mem_levelMonoid (L : FunctionFieldForm g K) {r m : ℕ} {τ : Fin m → Fin r → ℤ} {t' : Fin m → Fin r → L.Eˣ}
    (ht : ∀ s i, L.valuation (t' s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i) {c : L.E} {n : ℤ} (hn : L.valuation c = L.valuation L.subfieldUniformizer ^ n) (a : Fin r → ℤ) :
    (c, a) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t' ↔ (Fin.snoc a n : Fin (r + 1) → ℤ) ∈ levelMonoid τ := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid, Set.mem_ofPred_eq, mem_levelMonoid_iff]
  refine forall_congr' fun s => ?_
  rw [valuation_mul_prod_eq_levelForm L ht hn a s]
  exact zpow_le_one_iff_right_of_lt_one₀ (valuation_subfieldUniformizer_pos L) (valuation_subfieldUniformizer_lt_one L)

theorem termOfMemRange_snoc (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (a : Fin r → ℤ) (n : ℤ) :
    levelTermOfMemRange L e he (Fin.snoc a n) = ((∏ i, levelCoordsOfMemRange L e he (Fin.castSucc i) ^ a i : L.FormFieldˣ) : L.FormField) * L.uniformizerForm ^ n := by
  rw [levelTermOfMemRange, Fin.prod_univ_castSucc, Units.val_mul, Units.val_zpow_eq_zpow_val, levelCoordsOfMemRange_last]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]

theorem snoc_init_last_eq_self {r : ℕ} (a : Fin (r + 1) → ℤ) : (Fin.snoc (fun i : Fin r => a (Fin.castSucc i)) (a (Fin.last r)) : Fin (r + 1) → ℤ) = a := by
  funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

theorem monomialTerm_eq_algebraMap_mul_termOfMemRange (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (c : L.E) (a : Fin r → ℤ) (n : ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (fun i => levelCoordsOfMemRange L e he (Fin.castSucc i)) (c, a) =
      algebraMap L.E L.FormField (c / L.subfieldUniformizer ^ n) * levelTermOfMemRange L e he (Fin.snoc a n) := by
  have h0 : algebraMap L.E L.FormField L.subfieldUniformizer ≠ 0 := fun h => subfieldUniformizer_ne_zero L ((algebraMap L.E L.FormField).injective (by rw [h, map_zero]))
  rw [termOfMemRange_snoc, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, map_div₀, map_zpow₀, FunctionFieldFormOver.uniformizerForm]
  field_simp

theorem isUnitIn_algebraMap_div_uniformizer_zpow (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {c : L.E} {n : ℤ} (hn : L.valuation c = L.valuation L.subfieldUniformizer ^ n) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (algebraMap L.E L.FormField (c / L.subfieldUniformizer ^ n)) :=
  isUnitIn_algebraMap_of_valuation_eq_one L S (by rw [map_div₀, map_zpow₀, hn]; exact div_self (zpow_ne_zero _ (valuation_subfieldUniformizer_pos L).ne'))

theorem termOfMemRange_eq_monomialTerm (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (a : Fin (r + 1) → ℤ) :
    levelTermOfMemRange L e he a = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (fun i => levelCoordsOfMemRange L e he (Fin.castSucc i)) (L.subfieldUniformizer ^ a (Fin.last r), fun i => a (Fin.castSucc i)) := by
  rw [monomialTerm_eq_algebraMap_mul_termOfMemRange L e he _ _ (a (Fin.last r)), snoc_init_last_eq_self, div_self (zpow_ne_zero _ (subfieldUniformizer_ne_zero L)), map_one, one_mul]

theorem isUnitIn_mul {L : FunctionFieldForm g K} {S : Subalgebra L.valuation.integer L.FormField} {a b : L.FormField} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S a) (hb : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S b) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (a * b) :=
  ⟨S.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact S.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {L : FunctionFieldForm g K} {S : Subalgebra L.valuation.integer L.FormField} {a : L.FormField} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S a) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

noncomputable def levelVertices (L : FunctionFieldForm g K) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (ht : ∀ s i, (t s i : g.Eb) ∈ L.E) : Fin m → Fin r → L.Eˣ :=
  fun s i => Units.mk0 ⟨t s i, ht s i⟩ (fun h => (t s i).ne_zero (congrArg Subtype.val h))

theorem valuation_levelVertices (L : FunctionFieldForm g K) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (ht : ∀ s i, (t s i : g.Eb) ∈ L.E) {τ : Fin m → Fin r → ℤ}
    (hτ : ∀ s i, g.vE (t s i : g.Eb) = g.vE L.ϖ ^ τ s i) (s : Fin m) (i : Fin r) :
    L.valuation (levelVertices L t ht s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i := hτ s i

theorem eq_mk_of_sameLogCoord (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R))
    (he : ∀ a, (C.e a : K) ∈ Set.range L.incl) (ht : ∀ s a, ((C.t s a : g.Eb)) ∈ L.E)
    (ys : Fin C.c → L.FormField) (hys : ∀ i, L.incl (ys i) = C.y i) (Ws : Fin C.d → L.FormField) (hWs : ∀ i, L.incl (Ws i) = C.W i)
    (C' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R))) (h : SameLogCoord L C C') :
    ∃ h1 h2 h3 h4 h5 h6 h7, C' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates.mk C.r C.c C.d C.m (fun i => levelCoordsOfMemRange L C.e he (Fin.castSucc i)) (levelVertices L C.t ht) ys Ws
      h1 h2 h3 h4 h5 h6 h7 := by
  obtain ⟨r', c', d', m', e', t', y', W', hor, sharp, maxl, res, sep, dim, bdry⟩ := C'
  obtain ⟨hr, hm, hc, hd, h1, h2, h3, h4⟩ := h
  dsimp only at hr hm hc hd
  subst hr hm hc hd
  simp only [Fin.cast_eq_self] at h1 h2 h3 h4
  have E1 : e' = fun i => levelCoordsOfMemRange L C.e he (Fin.castSucc i) :=
    funext fun i => Units.ext (L.incl.injective (by rw [h1, inclusion_levelCoordsOfMemRange_castSucc]))
  have E2 : t' = levelVertices L C.t ht := funext fun s => funext fun i => Units.ext (Subtype.ext (h2 s i))
  have E3 : y' = ys := funext fun i => L.incl.injective (by rw [h3, hys])
  have E4 : W' = Ws := funext fun i => L.incl.injective (by rw [h4, hWs])
  subst E1 E2 E3 E4
  exact ⟨hor, sharp, maxl, res, sep, dim, bdry, rfl⟩

noncomputable def levelLogCoord (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R))
    (he : ∀ a, (C.e a : K) ∈ Set.range L.incl) (ht : ∀ s a, ((C.t s a : g.Eb)) ∈ L.E)
    (ys : Fin C.c → L.FormField) (hys : ∀ i, L.incl (ys i) = C.y i) (Ws : Fin C.d → L.FormField) (hWs : ∀ i, L.incl (Ws i) = C.W i)
    (C' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R))) (h : SameLogCoord L C C') :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R)) :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates.mk C.r C.c C.d C.m (fun i => levelCoordsOfMemRange L C.e he (Fin.castSucc i)) (levelVertices L C.t ht) ys Ws
    (by obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := eq_mk_of_sameLogCoord L C he ht ys hys Ws hWs C' h; exact h1)
    (by obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := eq_mk_of_sameLogCoord L C he ht ys hys Ws hWs C' h; exact h2)
    (by obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := eq_mk_of_sameLogCoord L C he ht ys hys Ws hWs C' h; exact h3)
    (by obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := eq_mk_of_sameLogCoord L C he ht ys hys Ws hWs C' h; exact h4)
    (by obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := eq_mk_of_sameLogCoord L C he ht ys hys Ws hWs C' h; exact h5)
    (by obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := eq_mk_of_sameLogCoord L C he ht ys hys Ws hWs C' h; exact h6)
    (by obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := eq_mk_of_sameLogCoord L C he ht ys hys Ws hWs C' h; exact h7)

section
variable (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R))
  (he : ∀ a, (C.e a : K) ∈ Set.range L.incl) (ht : ∀ s a, ((C.t s a : g.Eb)) ∈ L.E)
  {τ : Fin C.m → Fin C.r → ℤ} (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ τ s i)
  (ys : Fin C.c → L.FormField) (hys : ∀ i, L.incl (ys i) = C.y i) (Ws : Fin C.d → L.FormField) (hWs : ∀ i, L.incl (Ws i) = C.W i)
  (C' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R))) (h : SameLogCoord L C C')

include ht hτ hys hWs h in
theorem exists_isUnitIn_div_levelTerm_of_mem_monomials (hMonomialEqUnitMulTerm : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm L.valuation) (hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (L.restrictSubalgebra R)) (f : L.FormField) (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal (L.restrictSubalgebra R)) :
    ∃ a ∈ levelMonoid τ, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) (f / levelTermOfMemRange L C.e he a) := by
  obtain ⟨⟨c, a⟩, hq, hc, hU⟩ := hMonomialEqUnitMulTerm L.FormField L.uniformizerIdeal (L.restrictSubalgebra R) hpt (levelLogCoord L C he ht ys hys Ws hWs C' h) f hf
  obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow L hc
  refine ⟨Fin.snoc a n, (mem_polytopeMonoid_iff_snoc_mem_levelMonoid L (valuation_levelVertices L C.t ht hτ) hn a).1 hq, ?_⟩
  have hu := isUnitIn_algebraMap_div_uniformizer_zpow L (L.restrictSubalgebra R) hn
  have e1 : f / levelTermOfMemRange L C.e he (Fin.snoc a n) =
      f / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (fun i => levelCoordsOfMemRange L C.e he (Fin.castSucc i)) (c, a) * algebraMap L.E L.FormField (c / L.subfieldUniformizer ^ n) := by
    rw [monomialTerm_eq_algebraMap_mul_termOfMemRange L C.e he c a n]
    have := hu.2.1
    have h2 : levelTermOfMemRange L C.e he (Fin.snoc a n) ≠ 0 := Units.ne_zero _
    field_simp
  rw [e1]
  exact isUnitIn_mul hU hu

def logCoordOfRadEq {L : FunctionFieldForm g K} {S : Subalgebra L.valuation.integer L.FormField} {πS πS' : Set L.FormField} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates S πS)
    (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S πS = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S πS') : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates S πS' :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates.mk C.r C.c C.d C.m C.e C.t C.y C.W C.hor C.sharp C.maxl C.res C.sep C.dim
    (by obtain ⟨ϖ, h1, h2, h3⟩ := C.bdry; exact ⟨ϖ, h1, h2, h ▸ h3⟩)

include hys hWs h in
theorem exists_isLogChart_away_of_isGeneratedOn (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint L.valuation) (π₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (A' : Subalgebra L.valuation.integer L.FormField)
    (hA' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A') (hRA : L.restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') (hgen : ∃ S : Set L.FormField, S.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn A' π₀ S)
    (hrad : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R)) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical (L.restrictSubalgebra R) (π₀ (L.restrictSubalgebra R))) :
    ∃ s ∈ A', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) s ∧ ∃ a₀, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π₀ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A' s)
      (fun i => levelCoordsOfMemRange L C.e he (Fin.castSucc i)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation (levelVertices L C.t ht)) ys Ws a₀ :=
  hGC L.FormField π₀ A' (L.restrictSubalgebra R) hA' hRA hgen (logCoordOfRadEq (levelLogCoord L C he ht ys hys Ws hWs C' h) hrad)

theorem isGeneratedOn_uniformizerIdeal (A' : Subalgebra L.valuation.integer L.FormField) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn A' L.uniformizerIdeal {L.uniformizerForm} :=
  ⟨Set.singleton_subset_iff.2 (algebraMap_subfield_mem_subalgebra_formField L A' (valuation_subfieldUniformizer_lt_one L).le), fun _ _ => rfl⟩

include hys hWs h in
theorem exists_isLogChart_away_uniformizerIdeal (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint L.valuation) (A' : Subalgebra L.valuation.integer L.FormField)
    (hA' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A') (hRA : L.restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') :
    ∃ s ∈ A', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) s ∧ ∃ a₀, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart L.uniformizerIdeal (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A' s)
      (fun i => levelCoordsOfMemRange L C.e he (Fin.castSucc i)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation (levelVertices L C.t ht)) ys Ws a₀ :=
  exists_isLogChart_away_of_isGeneratedOn L C he ht ys hys Ws hWs C' h hGC L.uniformizerIdeal A' hA' hRA ⟨_, Set.finite_singleton _, isGeneratedOn_uniformizerIdeal L A'⟩ rfl
end

theorem termOfMemRange_mem_of_isLogChart (L : FunctionFieldForm g K) {r m c d : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl)
    {τ : Fin m → Fin r → ℤ} {t' : Fin m → Fin r → L.Eˣ} (ht : ∀ s i, L.valuation (t' s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i)
    {π₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {A : Subalgebra L.valuation.integer L.FormField} {ys : Fin c → L.FormField} {Ws : Fin d → L.FormField} {a₀ : L.E × (Fin r → ℤ)}
    (hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π₀ A (fun i => levelCoordsOfMemRange L e he (Fin.castSucc i)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t') ys Ws a₀)
    {a : Fin (r + 1) → ℤ} (ha : a ∈ levelMonoid τ) : levelTermOfMemRange L e he a ∈ A := by
  obtain ⟨hPA, _⟩ := hLC.2.2.1
  apply hPA
  refine Algebra.subset_adjoin (Or.inl (Or.inl ⟨(L.subfieldUniformizer ^ a (Fin.last r), fun i => a (Fin.castSucc i)), ?_, termOfMemRange_eq_monomialTerm L e he a⟩))
  rw [mem_polytopeMonoid_iff_snoc_mem_levelMonoid L ht (map_zpow₀ _ _ _), snoc_init_last_eq_self]; exact ha

end
end Desingularization.SemistableReduction.LevelIdeals
