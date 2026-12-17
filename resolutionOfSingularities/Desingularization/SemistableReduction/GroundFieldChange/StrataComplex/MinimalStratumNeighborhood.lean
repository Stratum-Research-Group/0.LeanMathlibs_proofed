import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.TriangulationIdeal

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

def ExistsChartNeighborhoodWithMinimalStratum : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb] (K : Type u) [Field K]
    [Algebra g.Eb K] (L : FunctionFieldForm g K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L V) (R : Subalgebra g.vE.integer K),
    IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V → (∀ R' ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R') →
    (∀ R' ∈ V, IsVertical g R' → HasLogCoordOfLevel L R' ∧ stratum g R' ∈ V) → R ∈ V → IsVertical g R →
    ∃ A : Subalgebra L.valuation.integer L.FormField, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ L.restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ s.𝒳 ∧
      ∀ R₁ ∈ V, IsVertical g R₁ → L.restrictSubalgebra R₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A → stratum g R ≤ stratum g R₁

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem mem_spanIn_monomials_of_isUnit_pow_div [IsAlgClosed kk] [CharZero kk] [CharZero g.Eb] (hLL : PropertiesAtAllLevels g) {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂ : ∀ i, FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L : ∀ i, FunctionFieldForm g (K i)} {k : ℕ}
    (hS : IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (i : Fin h) (hϖ : (L i).ϖ ^ c = (L₂ i).ϖ)
    {R R₁ : Subalgebra g.vE.integer (K i)} (hRV : R ∈ V i) (hRv : IsVertical g R) (hR₁V : R₁ ∈ V i) (hR₁v : IsVertical g R₁)
    (hst : stratum g R ≤ stratum g R₁) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g (K i) R))
    (he₂ : ∀ a, (C.e a : K i) ∈ Set.range (L₂ i).incl) (he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl)
    (τ₂ : Fin C.m → Fin C.r → ℤ) (hτ₂ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L₂ i).ϖ ^ τ₂ s a)
    (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin (r (cellAt i R)) → ℤ) →+ ℤ))
    (hcc : IsCellChart (L₂ i) C.e he₂ τ₂ (Vc (cellAt i R)) (ℓ (cellAt i R)) (ev i (cellAt i R)) E)
    {A : Subalgebra (L i).valuation.integer (L i).FormField} {c' d' : ℕ} {y' : Fin c' → (L i).FormField} {W' : Fin d' → (L i).FormField} {a₀ : (L i).E × (Fin C.r → ℤ)}
    {t' : Fin C.m → Fin C.r → (L i).Eˣ} (ht' : ∀ s a, (L i).valuation (t' s a : (L i).E) = (L i).valuation (L i).subfieldUniformizer ^ ((c : ℤ) * τ₂ s a))
    (hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart (L i).uniformizerIdeal A (fun j => levelCoordsOfMemRange (L i) C.e he (Fin.castSucc j)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid (L i).valuation t') y' W' a₀)
    (hS₁A : (L i).restrictSubalgebra R₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A)
    (hunits : ∀ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (L i).uniformizerIdeal ((L i).restrictSubalgebra R₁), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra (stratum g R₁)) m →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra R₁) m)
    (F : Finset (Fin (C.r + 1) → ℤ))
    (hF : ∀ a ∈ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, ∃ f ∈ F, a - f ∈ dualConeMonoid E c (Vc (cellAt i R)))
    (y : (L i).FormField) (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (L i).uniformizerIdeal ((L i).restrictSubalgebra R₁))
    (m : K i) (hm : m ∈ levelMonomials (L₂ i) R₁) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₁ ((L i).incl y ^ c / m))
    (hineq : ∀ t ∈ T (cellAt i R₁), ∀ w ∈ t, (c : ℤ) * (ω (cellAt i R₁) w + k) ≤ ev i (cellAt i R₁) m w) :
    y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ((L i).restrictSubalgebra R₁) {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f} := by
  classical
  have hc1 : 1 ≤ c := hO.1
  have hmem : ∀ b ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) b ∈ (L i).restrictSubalgebra R₁ :=
    fun b hb => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties.le_of_mem_spec hS₁A (termOfMemRange_mem_of_isLogChart (L i) C.e he ht' hLC hb)
  have hQ : ∀ a, a ∈ dualConeMonoid E c (Vc (cellAt i R)) ↔ a ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a) :=
    fun a => (hcc.2.2 (powExponent c a)).symm.trans (mem_levelMonoid_natCast_mul_iff τ₂ c a).symm
  have hle : le (cellAt i R₁) (cellAt i R) :=
    (hS.2.2.2.2.2.2.1 i (cellAt i R) (cellAt i R₁) (hS.2.2.1 i R hRV hRv).1 (hS.2.2.1 i R₁ hR₁V hR₁v).1).2
      ⟨R, hRV, R₁, hR₁V, hRv, hR₁v, rfl, rfl, hst⟩
  have h6 := hS.2.2.2.2.2.1 i R₁ hR₁V hR₁v
  have h10 := hS.2.2.2.2.2.2.2 i R hRV R₁ hR₁V hRv hR₁v hle
  have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint ((L i).restrictSubalgebra R₁) := ⟨A, hLC.1, hS₁A⟩
  obtain ⟨C'', τ'', φ, hτ'', -, -, hCQ, -, hφu⟩ := exists_logCoordinates_termOfMemRange (L i) C.e he ht' hLC
    (LogChartAxioms.pointsOfLogChartGood (L i).valuation (hLL.openE (L i).toDiscreteSubfieldOver) (hLL.inf (L i).toDiscreteSubfieldOver))
    (LogChartAxioms.chartExponentMemUnitFaceGroup (L i).valuation (hLL.openE (L i).toDiscreteSubfieldOver) (hLL.inf (L i).toDiscreteSubfieldOver)) hS₁A (uniformizerForm_mem_nonunitsIn_of_isVertical (L i) hR₁v)
  obtain ⟨a'', ha'', hU''⟩ := monomialEqUnitMulTerm_levelMonomial (L i) C'' hτ''
    (LogChartAxioms.monomialEqUnitMulTerm (L i).valuation (hLL.openE (L i).toDiscreteSubfieldOver) (hLL.inf (L i).toDiscreteSubfieldOver)) hpt y hy
  rw [hCQ] at ha''
  obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha''
  have huq : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra R₁) (y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q) := by
    have h2 := isUnitIn_mul_left hU'' (isUnitIn_inv (hφu q))
    have hne1 : levelTerm (L i) C''.e (φ q) ≠ 0 := levelTerm_ne_zero _ _ _
    have hne2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q ≠ 0 := Units.ne_zero _
    have : y / levelTerm (L i) C''.e (φ q) * (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q / levelTerm (L i) C''.e (φ q))⁻¹ =
        y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q := by field_simp
    exact this ▸ h2
  have hsq : powExponent c q ∈ levelMonoid τ₂ := (mem_levelMonoid_natCast_mul_iff τ₂ c q).1 hq
  have hpwq := inclusion_prod_coordsOfMemRange_zpow_pow (L₂ i) (L i) c hϖ C.e he₂ he q
  have hxq : (L i).incl (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g (K i)) R₁ :=
    (inclusion_mem_monomials_iff _ _ _).2 (formTerm_mem_formMonomials_of_mem (L i) C.e he _ _ hmem q hq)
  have hmq1 : (L₂ i).incl ((∏ t, levelCoordsOfMemRange (L₂ i) C.e he₂ t ^ (powExponent c q) t : (L₂ i).FormFieldˣ) : (L₂ i).FormField) ∈
      levelMonomials (L₂ i) (stratum g R₁) :=
    levelMonomials_subset_stratum _ _ ⟨hpwq ▸ pow_mem_monomials_of_mem_polytopeMonoid hxq c, ⟨_, rfl⟩⟩
  have hm1 : m ∈ levelMonomials (L₂ i) (stratum g R₁) := levelMonomials_subset_stratum _ _ hm
  have hratio : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₁ (m / (L₂ i).incl ((∏ t, levelCoordsOfMemRange (L₂ i) C.e he₂ t ^ (powExponent c q) t : (L₂ i).FormFieldˣ) : (L₂ i).FormField)) := by
    have h1 := isUnitIn_mul_of_isUnitIn_valuedField (isUnitIn_inv_of_isUnitIn hU) (isUnitIn_pow (isUnitIn_inclusion_of_isUnitIn_restrict (L i) R₁ huq) c)
    have hm0 : m ≠ 0 := hm.1.2.1
    have hy0 : (L i).incl y ≠ 0 := hy.2.1 ∘ fun h0 => (L i).incl.injective (by rw [h0, map_zero])
    have hq0 : (L i).incl (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q) ≠ 0 :=
      (map_ne_zero _).2 (Units.ne_zero _)
    have : ((L i).incl y ^ c / m)⁻¹ * ((L i).incl (y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q)) ^ c =
        m / (L₂ i).incl ((∏ t, levelCoordsOfMemRange (L₂ i) C.e he₂ t ^ (powExponent c q) t : (L₂ i).FormFieldˣ) : (L₂ i).FormField) := by
      rw [← hpwq, map_div₀, div_pow, inv_div]
      show m / (L i).incl y ^ c * ((L i).incl y ^ c / (L i).incl (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q) ^ c) = _
      rw [div_mul_div_comm, mul_comm ((L i).incl y ^ c), mul_div_mul_right _ _ (pow_ne_zero c hy0)]
      rfl
    rwa [this] at h1
  have hevq := (h6.1 m hm1 _ hmq1).2.2 (isUnitIn_mono (le_stratum g R₁) hratio)
  have hmqR := levelMonomials_subset_stratum _ _ (inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials (L₂ i) R hRv C he₂ τ₂ hτ₂ _ hsq)
  have hφ : ∀ t ∈ T (cellAt i R₁), ∀ w ∈ t, (c : ℤ) * (ω (cellAt i R₁) w + k) ≤ powMonomialClass E c q (gm (cellAt i R₁) (cellAt i R) w) := by
    intro t ht w hw
    have := hineq t ht w hw
    rw [hevq, ← h10 _ hmqR w, hcc.2.1 _ hsq] at this
    exact this
  obtain ⟨u, hu, hu0⟩ := hS.1.2.2.2.1 _ _ hle
  have hxQ : liftToFormModel c (E.symm u) ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a) := by
    refine (hQ _).1 fun v hv => ?_
    show 0 ≤ powMonomialClass E c (liftToFormModel c (E.symm u)) v
    rw [powMonomialClass_lift, AddMonoidHom.smul_apply, smul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg c) (hu v hv)
  have hug : ∀ w, u (gm (cellAt i R₁) (cellAt i R) w) = 0 := by
    intro w
    obtain ⟨a, ha0, ha⟩ := Desingularization.SemistableReduction.LevelIdeals.PolyhedralComplexOfStrata.isFullDimensional_of_isStrataComplex hS (cellAt i R₁) w
    have h1 : ∀ z ∈ Submodule.span ℤ (Vc (cellAt i R₁) : Set (Fin (r (cellAt i R₁)) → ℤ)),
        u (gm (cellAt i R₁) (cellAt i R) z) = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz => exact ((hu0 _).1 (Finset.mem_image_of_mem _ hz)).2
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_zsmul, map_zsmul, hx, smul_zero]
    have := h1 _ ha
    rw [map_zsmul, map_zsmul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left ha0
  have hsx : powExponent c (liftToFormModel c (E.symm u)) ∈ levelMonoid τ₂ := (mem_levelMonoid_natCast_mul_iff τ₂ c _).1 hxQ
  have hpwx := inclusion_prod_coordsOfMemRange_zpow_pow (L₂ i) (L i) c hϖ C.e he₂ he (liftToFormModel c (E.symm u))
  have hxx : (L i).incl (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (liftToFormModel c (E.symm u))) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g (K i)) R₁ :=
    (inclusion_mem_monomials_iff _ _ _).2 (formTerm_mem_formMonomials_of_mem (L i) C.e he _ _ hmem _ hxQ)
  have hmx1 : (L₂ i).incl ((∏ t, levelCoordsOfMemRange (L₂ i) C.e he₂ t ^ (powExponent c (liftToFormModel c (E.symm u))) t : (L₂ i).FormFieldˣ) : (L₂ i).FormField) ∈
      levelMonomials (L₂ i) (stratum g R₁) :=
    levelMonomials_subset_stratum _ _ ⟨hpwx ▸ pow_mem_monomials_of_mem_polytopeMonoid hxx c, ⟨_, rfl⟩⟩
  have hmxR := levelMonomials_subset_stratum _ _ (inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials (L₂ i) R hRv C he₂ τ₂ hτ₂ _ hsx)
  have hevx : ev i (cellAt i R₁) ((L₂ i).incl ((∏ t, levelCoordsOfMemRange (L₂ i) C.e he₂ t ^ (powExponent c (liftToFormModel c (E.symm u))) t : (L₂ i).FormFieldˣ) :
      (L₂ i).FormField)) = 0 := by
    refine AddMonoidHom.ext fun w => ?_
    rw [← h10 _ hmxR w, hcc.2.1 _ hsx, powExponent_lift, map_zsmul, AddEquiv.apply_symm_apply, AddMonoidHom.smul_apply, hug,
      smul_zero, AddMonoidHom.zero_apply]
  have hone : (1 : K i) ∈ levelMonomials (L₂ i) (stratum g R₁) := Desingularization.SemistableReduction.LevelIdeals.PolyhedralComplexOfStrata.one_mem_levelMonomials hm1
  have hev1 : ev i (cellAt i R₁) 1 = 0 := by
    have := (h6.1 1 hone 1 hone).1
    rw [mul_one] at this
    calc ev i (cellAt i R₁) 1 = ev i (cellAt i R₁) 1 + ev i (cellAt i R₁) 1 - ev i (cellAt i R₁) 1 := by abel
      _ = 0 := by rw [← this, sub_self]
  have hUx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (stratum g R₁)
      ((L₂ i).incl ((∏ t, levelCoordsOfMemRange (L₂ i) C.e he₂ t ^ (powExponent c (liftToFormModel c (E.symm u))) t : (L₂ i).FormFieldˣ) : (L₂ i).FormField)) := by
    have := (h6.1 _ hmx1 1 hone).2.1 (by rw [hevx, hev1])
    rwa [div_one] at this
  have hUx' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra R₁) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (liftToFormModel c (E.symm u))) := by
    have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra (stratum g R₁)) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (liftToFormModel c (E.symm u)) ^ c) :=
      isUnitIn_restrictSubalgebra_of_isUnitIn_inclusion (L i) _ (by rw [map_pow]; exact hpwx ▸ hUx)
    have h2 := hunits _ (by
      rw [← laurentMonomial_nsmul_eq_pow]
      exact formTerm_mem_formMonomials_of_mem (L i) C.e he _ _ hmem _ (AddSubmonoid.nsmul_mem _ hxQ c)) h1
    exact isUnitIn_of_pow (hmem _ hxQ) hc1 h2
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  obtain ⟨N, hN⟩ := exists_le_add_mul_of_le_on_face (ωj := fun w => (c : ℤ) * (ω (cellAt i R₁) w + k))
    (ωi := fun w => (c : ℤ) * (ω (cellAt i R) w + k)) (gm (cellAt i R₁) (cellAt i R)) (hO.2.1 (cellAt i R))
    (hO.2.2.2.2.1 _ _ hle) (fun s hs v hv => by rw [hO.2.2.2.2.2.1 _ _ hle s hs v hv]) ((c : ℤ) • u)
    (fun v hv => by rw [AddMonoidHom.smul_apply, smul_eq_mul]; exact mul_nonneg (Int.natCast_nonneg c) (hu v hv))
    (fun v => by rw [hu0 v, AddMonoidHom.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc0])
    (powMonomialClass E c q) hφ
  have hqx : q + N • liftToFormModel c (E.symm u) ∈ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k := by
    intro t ht w hw
    have := hN t ht w hw
    rw [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, powMonomialClass_lift, nsmul_eq_mul]
    rw [AddMonoidHom.smul_apply, smul_eq_mul] at this
    push_cast
    simp only [Pi.smul_apply, smul_eq_mul] at *
    linarith
  obtain ⟨f, hfF, hd⟩ := hF _ hqx
  have hdQ := (hQ _).1 hd
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (q + N • liftToFormModel c (E.symm u) - f) * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f =
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (liftToFormModel c (E.symm u)) ^ N := by
    rw [← laurentMonomial_add_eq_mul, sub_add_cancel, laurentMonomial_add_eq_mul, laurentMonomial_nsmul_eq_pow]
  have hq0 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q ≠ 0 := Units.ne_zero _
  have hx0 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (liftToFormModel c (E.symm u)) ≠ 0 := Units.ne_zero _
  have heq : y = (y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q *
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (q + N • liftToFormModel c (E.symm u) - f) *
      (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (liftToFormModel c (E.symm u)))⁻¹ ^ N) * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f := by
    rw [mul_assoc (y / _ * _), mul_comm ((_)⁻¹ ^ N), ← mul_assoc (y / _ * _), mul_assoc (y / _), h1]
    field_simp
    rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hx0), mul_one]
  have hcoef : y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q *
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (q + N • liftToFormModel c (E.symm u) - f) *
      (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (liftToFormModel c (E.symm u)))⁻¹ ^ N ∈ (L i).restrictSubalgebra R₁ :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ huq.1 (hmem _ hdQ)) (Subalgebra.pow_mem _ hUx'.2.2 N)
  rw [heq]
  have : (y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q *
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (q + N • liftToFormModel c (E.symm u) - f) *
      (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (liftToFormModel c (E.symm u)))⁻¹ ^ N) * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f =
      (⟨_, hcoef⟩ : (L i).restrictSubalgebra R₁) • Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hfF, rfl⟩)

theorem triangulationIdeal_eq_span_monomials [IsAlgClosed kk] [CharZero kk] [CharZero g.Eb] (hLL : PropertiesAtAllLevels g) {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂ : ∀ i, FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L : ∀ i, FunctionFieldForm g (K i)} {k : ℕ}
    (hS : IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (hk : ∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) (i : Fin h) (hϖ : (L i).ϖ ^ c = (L₂ i).ϖ)
    {R R₁ : Subalgebra g.vE.integer (K i)} (hRV : R ∈ V i) (hRv : IsVertical g R) (hR₁V : R₁ ∈ V i) (hR₁v : IsVertical g R₁)
    (hFF₀ : FormOfExtendedSubmoduleEq.{u}) (hP₁ : IsPointDefinedOverForm (L i) R₁) (hst : stratum g R ≤ stratum g R₁) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g (K i) R))
    (he₂ : ∀ a, (C.e a : K i) ∈ Set.range (L₂ i).incl) (he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl)
    (τ₂ : Fin C.m → Fin C.r → ℤ) (hτ₂ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L₂ i).ϖ ^ τ₂ s a)
    (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin (r (cellAt i R)) → ℤ) →+ ℤ))
    (hcc : IsCellChart (L₂ i) C.e he₂ τ₂ (Vc (cellAt i R)) (ℓ (cellAt i R)) (ev i (cellAt i R)) E)
    {A : Subalgebra (L i).valuation.integer (L i).FormField} {c' d' : ℕ} {y' : Fin c' → (L i).FormField} {W' : Fin d' → (L i).FormField} {a₀ : (L i).E × (Fin C.r → ℤ)}
    {t' : Fin C.m → Fin C.r → (L i).Eˣ} (ht' : ∀ s a, (L i).valuation (t' s a : (L i).E) = (L i).valuation (L i).subfieldUniformizer ^ ((c : ℤ) * τ₂ s a))
    (hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart (L i).uniformizerIdeal A (fun j => levelCoordsOfMemRange (L i) C.e he (Fin.castSucc j)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid (L i).valuation t') y' W' a₀)
    (hS₁A : (L i).restrictSubalgebra R₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A)
    (hunits : ∀ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (L i).uniformizerIdeal ((L i).restrictSubalgebra R₁), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra (stratum g R₁)) m →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra R₁) m)
    (F : Finset (Fin (C.r + 1) → ℤ)) (hFsub : ↑F ⊆ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k)
    (hF : ∀ a ∈ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, ∃ f ∈ F, a - f ∈ dualConeMonoid E c (Vc (cellAt i R))) :
    (L i).restrictSet (concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁) =
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ((L i).restrictSubalgebra R₁) {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f} := by
  have hmem : ∀ b ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) b ∈ (L i).restrictSubalgebra R₁ :=
    fun b hb => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties.le_of_mem_spec hS₁A (termOfMemRange_mem_of_isLogChart (L i) C.e he ht' hLC hb)
  set I' := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ((L i).restrictSubalgebra R₁) {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f} with hI'
  apply Set.Subset.antisymm
  · have hsub : concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁ ⊆ (L i).extendIdeal R₁ I' := by
      simp only [concaveFunctionIdeal, if_pos hR₁v]
      apply Submodule.span_mono
      rintro x ⟨hxM, m, hm, hU, hineq⟩
      obtain ⟨hxMo, y, rfl⟩ := hxM
      exact ⟨y, mem_spanIn_monomials_of_isUnit_pow_div hLL hS hO i hϖ hRV hRv hR₁V hR₁v hst C he₂ he τ₂ hτ₂ E hcc ht' hLC hS₁A hunits F hF y
        ((inclusion_mem_monomials_iff _ _ _).1 hxMo) m hm hU hineq, rfl⟩
    have hFF := hFF₀ kk g (K i) (L i) R₁ (Or.inr ⟨hR₁v, hP₁⟩) I' (span_idem _ _)
    intro x hx
    have : x ∈ (L i).restrictSet ((L i).extendIdeal R₁ I') := hsub hx
    rwa [hFF] at this
  · intro x hx
    show (L i).incl x ∈ concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact concaveFunctionIdeal_sup hS hO hk i hϖ hRV hRv hR₁V hR₁v hst C he₂ he τ₂ hτ₂ E hcc hmem f (hFsub hf)
    | zero => rw [map_zero]; simp only [concaveFunctionIdeal, if_pos hR₁v]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]; simp only [concaveFunctionIdeal, if_pos hR₁v] at hx hy ⊢; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; simp only [concaveFunctionIdeal, if_pos hR₁v] at hx ⊢
      exact Submodule.smul_mem _ (⟨(L i).incl a, a.2⟩ : R₁) hx

end
end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
