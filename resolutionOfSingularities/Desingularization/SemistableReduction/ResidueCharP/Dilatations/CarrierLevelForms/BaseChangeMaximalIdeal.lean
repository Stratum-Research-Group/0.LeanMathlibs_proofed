import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BaseChangePoint
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.LevelFieldLinearIndependence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}

noncomputable def baseChangeMaximalIdealSpan (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : Set K :=
  (Submodule.span (L.baseChangeSubalgebra S) {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c} : Set K)

theorem algebraMap_mem_baseChangeSubalgebra_of_valuation_le_one (c : g.Eb) (hc : g.vE c ≤ 1) (S : Subalgebra L.valuation.integer L.FormField) : algebraMap g.Eb K c ∈ L.baseChangeSubalgebra S :=
  (L.baseChangeSubalgebra S).algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem exists_sub_mem_baseChangeMaximalIdealSpan (S : Subalgebra L.valuation.integer L.FormField) : ∀ b ∈ L.baseChangeSubalgebra S, ∃ s ∈ S, b - L.incl s ∈ baseChangeMaximalIdealSpan L S := by
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨s, hs, by rw [sub_self]; exact Submodule.zero_mem _⟩
  | algebraMap c =>
    obtain ⟨e, he, hce⟩ := g.full (c : g.Eb) c.2
    have he1 : g.vE e ≤ 1 := by
      have h : e = (c : g.Eb) - ((c : g.Eb) - e) := by ring
      rw [h]
      exact (g.vE.map_sub _ _).trans (max_le c.2 hce.le)
    let e' : L.valuation.integer := ⟨⟨e, L.le he⟩, he1⟩
    refine ⟨algebraMap L.valuation.integer L.FormField e', S.algebraMap_mem e', ?_⟩
    have h1 : L.incl (algebraMap L.valuation.integer L.FormField e') = algebraMap g.Eb K e := L.compat ⟨e, L.le he⟩
    have h2 : (algebraMap g.vE.integer K c) = algebraMap g.Eb K (c : g.Eb) := rfl
    rw [h1, h2, ← map_sub]
    exact Submodule.subset_span ⟨_, hce, rfl⟩
  | add x y hx hy h1 h2 =>
    obtain ⟨s₁, hs₁, e₁⟩ := h1
    obtain ⟨s₂, hs₂, e₂⟩ := h2
    refine ⟨s₁ + s₂, S.add_mem hs₁ hs₂, ?_⟩
    have : x + y - L.incl (s₁ + s₂) = (x - L.incl s₁) + (y - L.incl s₂) := by rw [map_add]; ring
    rw [this]
    exact Submodule.add_mem _ e₁ e₂
  | mul x y hx hy h1 h2 =>
    obtain ⟨s₁, hs₁, e₁⟩ := h1
    obtain ⟨s₂, hs₂, e₂⟩ := h2
    refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, ?_⟩
    have : x * y - L.incl (s₁ * s₂) = (⟨y, hy⟩ : L.baseChangeSubalgebra S) • (x - L.incl s₁) +
        (⟨L.incl s₁, Algebra.subset_adjoin ⟨s₁, hs₁, rfl⟩⟩ : L.baseChangeSubalgebra S) • (y - L.incl s₂) := by
      simp only [Subalgebra.smul_def, smul_eq_mul, map_mul]; ring
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ e₁) (Submodule.smul_mem _ _ e₂)

theorem algebraMap_valuedField_mem_nonunitsIn_of_valuation_lt_one {R : Subalgebra g.vE.integer K} (hV : IsVertical g R) (c : g.Eb) (hc : g.vE c < 1) :
    algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  refine ⟨R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer), fun hu => hV.2 ?_⟩
  have hπ0 : 0 < g.vE g.π := by
    rw [pos_iff_ne_zero]; exact (map_ne_zero g.vE).2 g.π_ne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hπ0 hc
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0] at hu; exact hu.2.1 (by simp)
  let w : g.Eb := c ^ n / g.π
  have hw : g.vE w ≤ 1 := by
    show g.vE (c ^ n / g.π) ≤ 1
    rw [map_div₀, map_pow, div_le_one hπ0]; exact hn.le
  have hwR : algebraMap g.Eb K w ∈ R := R.algebraMap_mem (⟨w, hw⟩ : g.vE.integer)
  refine ⟨R.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer), by simpa using g.π_ne, ?_⟩
  have : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K w * ((algebraMap g.Eb K c)⁻¹) ^ n := by
    rw [← map_inv₀, ← map_inv₀, ← map_pow, ← map_mul]
    congr 1
    simp only [w]
    rw [inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (pow_ne_zero n hc0), one_div]
  rw [this]
  exact R.mul_mem hwR (R.pow_mem hu.2.2 n)

theorem baseChangeMaximalIdealSpan_subset_nonunitsIn (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) {S : Subalgebra L.valuation.integer L.FormField} {R : Subalgebra g.vE.integer K} (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R)
    (hV : IsVertical g R) (hSR : L.baseChangeSubalgebra S ≤ R) : baseChangeMaximalIdealSpan L S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  have hsp := hBo.nonU_add hR
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    exact algebraMap_valuedField_mem_nonunitsIn_of_valuation_lt_one hV c hc
  | zero => exact ⟨R.zero_mem, fun h => h.2.1 rfl⟩
  | add x y _ _ h1 h2 =>
    rw [← hsp]
    exact Submodule.add_mem _ (Submodule.subset_span h1) (Submodule.subset_span h2)
  | smul r x _ h1 =>
    rw [← hsp]
    have : r • x = (⟨r, hSR r.2⟩ : R) • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
end

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {K' : Type u} [Field K'] [Algebra kk K']

theorem baseChangePoint_isLocal_and_vertical (hN : IsMaximalIdealOfLocalForm.{u}) (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) {ξ : Subalgebra L.valuation.integer L.FormField} {ρ : ξ →+* K'} (hρ : IsResidueMap L ξ ρ)
    (hv : IsInClosedFiber L ξ) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (L.baseChangePoint ξ) ∧ L.restrictSubalgebra (L.baseChangePoint ξ) = ξ ∧ IsVertical g (L.baseChangePoint ξ) ∧ IsPointDefinedOverForm L (L.baseChangePoint ξ) := by
  have hadd : ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ, ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ, a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
    intro a ha b hb
    have ha' := (hρ.ker ⟨a, ha.1⟩).2 ha
    have hb' := (hρ.ker ⟨b, hb.1⟩).2 hb
    have := (hρ.ker (⟨a, ha.1⟩ + ⟨b, hb.1⟩)).1 (by rw [RingHom.map_add, ha', hb', add_zero])
    exact this
  obtain ⟨hmax, hdn, hvert, hpt⟩ := hN kk g K L ξ hv hadd
  have hspec : L.baseChangePoint ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.baseChangeSubalgebra ξ) := ⟨L.extendedMaxIdeal ξ, hmax.isPrime, rfl⟩
  exact ⟨(hBo.spec_iff.1 hspec).1, hdn, hvert, hpt⟩

theorem exists_isResidueMapExtension (hN : IsMaximalIdealOfLocalForm.{u}) (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) {ξ : Subalgebra L.valuation.integer L.FormField} {ρ : ξ →+* K'} (hρ : IsResidueMap L ξ ρ)
    (hv : IsInClosedFiber L ξ) : ∃ ρo : L.baseChangePoint ξ →+* K', IsResidueMapExtension L ξ ρ ρo ∧ ∀ x : L.baseChangePoint ξ, ¬ IsUnit x → ρo x = 0 := by
  obtain ⟨hlocP, hdn, hvert, -⟩ := baseChangePoint_isLocal_and_vertical hN hBo hρ hv
  haveI : IsLocalRing (L.baseChangePoint ξ) := hBo.loc_iff.1 hlocP
  let res := IsLocalRing.residue (L.baseChangePoint ξ)
  let j : ξ →+* IsLocalRing.ResidueField (L.baseChangePoint ξ) := res.comp (toBaseChangePoint L ξ)
  have hres_eq : ∀ a b : L.baseChangePoint ξ, ((a : K) - b) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangePoint ξ) → res a = res b := by
    intro a b hab
    apply Ideal.Quotient.eq.2
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hBo.isU_iff]
    exact hab.2
  have hnu : ∀ s : ξ, (s : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ → ¬ IsUnit (toBaseChangePoint L ξ s) := by
    intro s hs hu
    rw [← hBo.isU_iff] at hu
    have hinv : L.incl (s : L.FormField)⁻¹ ∈ L.baseChangePoint ξ := by rw [map_inv₀]; exact hu.2.2
    have hmem : (s : L.FormField)⁻¹ ∈ ξ := by
      have h' : (s : L.FormField)⁻¹ ∈ L.restrictSubalgebra (L.baseChangePoint ξ) := hinv
      rwa [hdn] at h'
    exact hs.2 ⟨s.2, fun h0 => hu.2.1 (by show L.incl (s : L.FormField) = 0; rw [h0, map_zero]), hmem⟩
  have hker : ∀ s : ξ, j s = 0 → ρ s = 0 := by
    intro s hs
    apply (hρ.ker s).2
    by_contra hns
    have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (s : L.FormField) := by
      by_contra h'; exact hns ⟨s.2, h'⟩
    have hs0 : (s : L.FormField) ≠ 0 := hU.2.1
    have hunit : IsUnit (toBaseChangePoint L ξ s) := by
      refine isUnit_iff_exists_inv.2 ⟨toBaseChangePoint L ξ ⟨(s : L.FormField)⁻¹, hU.2.2⟩, ?_⟩
      rw [← map_mul]
      have : s * ⟨(s : L.FormField)⁻¹, hU.2.2⟩ = 1 := Subtype.ext (by simp [hs0])
      rw [this, map_one]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hunit hs
  have hupA : ∀ b (hb : b ∈ L.baseChangeSubalgebra ξ), ∃ s : ξ, res ⟨b, baseChangeSubalgebra_le_baseChangePoint L ξ hb⟩ = j s := by
    intro b hb
    obtain ⟨s, hs, e⟩ := exists_sub_mem_baseChangeMaximalIdealSpan ξ b hb
    exact ⟨⟨s, hs⟩, hres_eq _ _ (baseChangeMaximalIdealSpan_subset_nonunitsIn hBo hlocP hvert (baseChangeSubalgebra_le_baseChangePoint L ξ) e)⟩
  have hsurj : Function.Surjective j := by
    rintro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective y
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · obtain ⟨s, hs⟩ := hupA x hx
        exact ⟨s, hs.symm⟩
      · obtain ⟨s, hs⟩ := hupA b b.2
        have hb0 : (b : K) ≠ 0 := by
          intro h0
          exact hb (by rw [(Subtype.ext h0 : b = 0)]; exact (L.extendedMaxIdeal ξ).zero_mem)
        have hbu : IsUnit (⟨b, baseChangeSubalgebra_le_baseChangePoint L ξ b.2⟩ : L.baseChangePoint ξ) :=
          isUnit_iff_exists_inv.2 ⟨⟨(b : K)⁻¹, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩, Subtype.ext (mul_inv_cancel₀ hb0)⟩
        have hjs : j s ≠ 0 := by rw [← hs]; exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hbu
        have hsU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (s : L.FormField) := by
          by_contra h'
          exact hjs (by
            have := hnu s ⟨s.2, h'⟩
            exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 this))
        refine ⟨⟨(s : L.FormField)⁻¹, hsU.2.2⟩, ?_⟩
        have e1 : j s * j ⟨(s : L.FormField)⁻¹, hsU.2.2⟩ = 1 := by
          rw [← map_mul]
          have : s * ⟨(s : L.FormField)⁻¹, hsU.2.2⟩ = 1 := Subtype.ext (by simp [hsU.2.1])
          rw [this, map_one]
        have e2 : res ⟨b, baseChangeSubalgebra_le_baseChangePoint L ξ b.2⟩ * res ⟨(b : K)⁻¹, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩ = 1 := by
          rw [← map_mul]
          have : (⟨b, baseChangeSubalgebra_le_baseChangePoint L ξ b.2⟩ : L.baseChangePoint ξ) * ⟨(b : K)⁻¹, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩ = 1 :=
            Subtype.ext (mul_inv_cancel₀ hb0)
          rw [this, map_one]
        rw [hs] at e2
        exact (eq_inv_of_mul_eq_one_right e1).trans (eq_inv_of_mul_eq_one_right e2).symm
    | algebraMap c =>
      obtain ⟨s, hs⟩ := hupA _ ((L.baseChangeSubalgebra ξ).algebraMap_mem c)
      exact ⟨s, hs.symm⟩
    | add x y hx hy h1 h2 =>
      obtain ⟨s₁, e₁⟩ := h1
      obtain ⟨s₂, e₂⟩ := h2
      refine ⟨s₁ + s₂, ?_⟩
      rw [RingHom.map_add, e₁, e₂]
      rfl
    | mul x y hx hy h1 h2 =>
      obtain ⟨s₁, e₁⟩ := h1
      obtain ⟨s₂, e₂⟩ := h2
      refine ⟨s₁ * s₂, ?_⟩
      rw [map_mul, e₁, e₂]
      rfl
  let ρb := RingHom.liftOfSurjective j hsurj ⟨ρ, fun s hs => RingHom.mem_ker.2 (hker s (RingHom.mem_ker.1 hs))⟩
  have hρb : ∀ s, ρb (j s) = ρ s := fun s => RingHom.liftOfSurjective_comp_apply j hsurj _ s
  refine ⟨ρb.comp res, ⟨fun f h => ?_, fun c => ?_⟩, fun x hx => ?_⟩
  · have : (⟨L.incl (f : L.FormField), h⟩ : L.baseChangePoint ξ) = toBaseChangePoint L ξ f := rfl
    rw [RingHom.comp_apply, this]
    exact hρb f
  · obtain ⟨e, he, hce⟩ := g.full (c : g.Eb) c.2
    have he1 : g.vE e ≤ 1 := by
      have h : e = (c : g.Eb) - ((c : g.Eb) - e) := by ring
      rw [h]
      exact (g.vE.map_sub _ _).trans (max_le c.2 hce.le)
    let e' : L.valuation.integer := ⟨⟨e, L.le he⟩, he1⟩
    have h1 : res (algebraMap g.vE.integer (L.baseChangePoint ξ) c) = j (algebraMap L.valuation.integer ξ e') := by
      apply hres_eq
      have h2 : ((toBaseChangePoint L ξ (algebraMap L.valuation.integer ξ e') : L.baseChangePoint ξ) : K) = algebraMap g.Eb K e := L.compat ⟨e, L.le he⟩
      rw [h2]
      show algebraMap g.Eb K (c : g.Eb) - algebraMap g.Eb K e ∈ _
      rw [← map_sub]
      exact algebraMap_valuedField_mem_nonunitsIn_of_valuation_lt_one hvert _ hce
    rw [RingHom.comp_apply, h1, hρb, hρ.compat]
    congr 1
    have h0 : g.ρ (c - ⟨e, he1⟩) = 0 := (g.ρ_ker _).2 hce
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  · rw [RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hx), map_zero]
end

def ChartLeOfDominates (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → DefinesLevelModel A L 𝔰 → ∀ R ∈ levelModel A L 𝔰, ∀ S ∈ L.formSpace A.variety,
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R S → ∀ m ∈ A.c.M, ∀ i, L.restrictSubalgebra (m.A i) ≤ R → L.restrictSubalgebra (m.A i) ≤ S

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}

theorem baseChangeSubalgebra_mono {S S' : Subalgebra L.valuation.integer L.FormField} (h : S ≤ S') : L.baseChangeSubalgebra S ≤ L.baseChangeSubalgebra S' :=
  Algebra.adjoin_mono (Set.image_mono h)

theorem mem_maximalIdeal_of_mem_baseChangeMaximalIdealSpan (S : Subalgebra L.valuation.integer L.FormField) : ∀ n ∈ baseChangeMaximalIdealSpan L S, ∃ h : n ∈ L.baseChangeSubalgebra S, (⟨n, h⟩ : L.baseChangeSubalgebra S) ∈ L.extendedMaxIdeal S := by
  intro n hn
  induction hn using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    exact ⟨algebraMap_mem_baseChangeSubalgebra_of_valuation_le_one c hc.le S, Ideal.subset_span (Or.inr ⟨c, hc, rfl⟩)⟩
  | zero => exact ⟨(L.baseChangeSubalgebra S).zero_mem, (L.extendedMaxIdeal S).zero_mem⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨hx, e1⟩ := h1
    obtain ⟨hy, e2⟩ := h2
    exact ⟨(L.baseChangeSubalgebra S).add_mem hx hy, (L.extendedMaxIdeal S).add_mem e1 e2⟩
  | smul r x _ h1 =>
    obtain ⟨hx, e1⟩ := h1
    exact ⟨(L.baseChangeSubalgebra S).mul_mem r.2 hx, (L.extendedMaxIdeal S).mul_mem_left r e1⟩
end

section
variable {K' : Type u} [Field K'] [Algebra kk K']

set_option maxHeartbeats 800000 in
theorem existsResidueMapAndCenter_of_isMaximalIdeal (hN : IsMaximalIdealOfLocalForm.{u}) (hFormOfVerticalLocalization : FormOfVerticalLocalization.{u}) (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hDS : ChartLeOfDominates g) : ExistsResidueMapAndCenter g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ h hρ
  have hv : IsInClosedFiber L ξ := h.str.1
  obtain ⟨hlocP, -, hvert, -⟩ := baseChangePoint_isLocal_and_vertical hN hBo hρ hv
  haveI : IsLocalRing (L.baseChangePoint ξ) := hBo.loc_iff.1 hlocP
  obtain ⟨ρo, hUp, hz⟩ := exists_isResidueMapExtension hN hBo hρ hv
  have hnz : ∀ x : L.baseChangePoint ξ, (x : A.K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangePoint ξ) → ρo x = 0 := fun x hx =>
    hz x (by rw [← hBo.isU_iff]; exact hx.2)
  refine ⟨ρo, hUp, fun R' R hBel => ?_⟩
  obtain ⟨hRY, hRξ, hdomR'⟩ := hBel
  obtain ⟨S, hS, -, -, -, -, -, -, hdom⟩ := h.op.1 hRY
  obtain ⟨R₁, hR₁, rfl⟩ := hS
  have hSR : L.restrictSubalgebra R₁ ≤ R := hdom.1
  have hSξ : L.restrictSubalgebra R₁ ≤ ξ := hSR.trans hRξ
  have hpiS : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R₁) := by
    refine ⟨(L.restrictSubalgebra R₁).algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer), fun hu => hv.2 ⟨hRξ (hSR hu.1), hu.2.1, hRξ (hSR hu.2.2)⟩⟩
  have hVR₁ : IsVertical g R₁ := by
    refine ⟨R₁.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer), fun hu => hpiS.2 ?_⟩
    obtain ⟨y, hyE, hy1, hπy⟩ := L.unif g.π L.pim g.π_lt
    have hpi : L.incl L.uniformizerForm = algebraMap g.Eb A.K L.ϖ := L.compat L.subfieldUniformizer
    have hϖ0 : L.ϖ ≠ 0 := L.ne
    have hinv : L.incl (L.uniformizerForm⁻¹) ∈ R₁ := by
      rw [map_inv₀, hpi]
      have : (algebraMap g.Eb A.K L.ϖ)⁻¹ = algebraMap g.Eb A.K y * (algebraMap g.Eb A.K g.π)⁻¹ := by
        rw [← map_inv₀, ← map_inv₀, ← map_mul, hπy]
        congr 1
        have hy0 : y ≠ 0 := by rintro rfl; exact g.π_ne (by rw [hπy, mul_zero])
        field_simp
      rw [this]
      exact R₁.mul_mem (R₁.algebraMap_mem (⟨y, hy1⟩ : g.vE.integer)) hu.2.2
    refine ⟨(L.restrictSubalgebra R₁).algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer), fun h0 => hϖ0 ?_, hinv⟩
    have : L.incl L.uniformizerForm = 0 := by rw [h0, map_zero]
    rw [hpi] at this
    exact (map_eq_zero_iff _ (algebraMap g.Eb A.K).injective).1 this
  have hPt : IsPointDefinedOverForm L R₁ := by
    obtain ⟨s, -, hsC, hXs⟩ := h.ok.cov
    have : R₁ ∈ ⋃ A' ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' := hXs ▸ hR₁
    simp only [Set.mem_iUnion] at this
    obtain ⟨Ac, hAc, p, hp, rfl⟩ := this
    exact (hFormOfVerticalLocalization kk g A.K L Ac p hp (hsC Ac hAc).2 hVR₁).1
  have hup : L.baseChangeSubalgebra (L.restrictSubalgebra R₁) ≤ L.baseChangePoint ξ := (baseChangeSubalgebra_mono hSξ).trans (baseChangeSubalgebra_le_baseChangePoint L ξ)
  have hkey : ∀ x ∈ L.baseChangePoint (L.restrictSubalgebra R₁), ∃ hx : x ∈ L.baseChangePoint ξ, ρo ⟨x, hx⟩ ∈ R' := by
    have hA : ∀ b ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R₁), ∃ s, ∃ hs : s ∈ L.restrictSubalgebra R₁, ∃ hb : b ∈ L.baseChangePoint ξ, ρo ⟨b, hb⟩ = ρ ⟨s, hSξ hs⟩ ∧
        b - L.incl s ∈ baseChangeMaximalIdealSpan L (L.restrictSubalgebra R₁) := by
      intro b hb
      obtain ⟨s, hs, e⟩ := exists_sub_mem_baseChangeMaximalIdealSpan (L.restrictSubalgebra R₁) b hb
      have hn := baseChangeMaximalIdealSpan_subset_nonunitsIn hBo hlocP hvert hup e
      have hsm : L.incl s ∈ L.baseChangePoint ξ := hup (Algebra.subset_adjoin ⟨s, hs, rfl⟩)
      refine ⟨s, hs, hup hb, ?_, e⟩
      calc ρo ⟨b, hup hb⟩ = ρo (toBaseChangePoint L ξ ⟨s, hSξ hs⟩) + ρo ⟨b - L.incl s, (L.baseChangePoint ξ).sub_mem (hup hb) hsm⟩ := by
            rw [← RingHom.map_add]
            congr 1
            exact Subtype.ext (by show b = L.incl s + (b - L.incl s); ring)
        _ = ρ ⟨s, hSξ hs⟩ := by
            rw [hnz ⟨b - L.incl s, (L.baseChangePoint ξ).sub_mem (hup hb) hsm⟩ hn, add_zero]
            exact hUp.ext ⟨s, hSξ hs⟩ _
    have himR : ∀ s (hs : s ∈ L.restrictSubalgebra R₁), ρ ⟨s, hSξ hs⟩ ∈ R' := fun s hs => hdomR'.1 (Algebra.subset_adjoin ⟨⟨s, hSξ hs⟩, hSR hs, rfl⟩)
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · obtain ⟨s, hs, hb', e, -⟩ := hA x hx
        exact ⟨hb', by rw [e]; exact himR s hs⟩
      · obtain ⟨s, hs, hb', e, hmO⟩ := hA b b.2
        have hsm : L.incl s ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R₁) := Algebra.subset_adjoin ⟨s, hs, rfl⟩
        have hsU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R₁) s := by
          by_contra hns
          apply hb
          obtain ⟨hm, hnI⟩ := mem_maximalIdeal_of_mem_baseChangeMaximalIdealSpan (L.restrictSubalgebra R₁) _ hmO
          have h1 : (⟨L.incl s, hsm⟩ : L.baseChangeSubalgebra (L.restrictSubalgebra R₁)) ∈ L.extendedMaxIdeal (L.restrictSubalgebra R₁) :=
            Ideal.subset_span (Or.inl ⟨s, ⟨hs, hns⟩, rfl⟩)
          have : b = (⟨L.incl s, hsm⟩ : L.baseChangeSubalgebra (L.restrictSubalgebra R₁)) + ⟨_, hm⟩ :=
            Subtype.ext (by show (b : A.K) = L.incl s + (b - L.incl s); ring)
          rw [this]
          exact (L.extendedMaxIdeal (L.restrictSubalgebra R₁)).add_mem h1 hnI
        have hn := baseChangeMaximalIdealSpan_subset_nonunitsIn hBo hlocP hvert hup hmO
        have hbU : IsUnit (⟨b, hb'⟩ : L.baseChangePoint ξ) := by
          by_contra hnb
          have hsU' : IsUnit (toBaseChangePoint L ξ ⟨s, hSξ hs⟩) := by
            refine isUnit_iff_exists_inv.2 ⟨toBaseChangePoint L ξ ⟨s⁻¹, hSξ hsU.2.2⟩, ?_⟩
            rw [← map_mul]
            have : (⟨s, hSξ hs⟩ : ξ) * ⟨s⁻¹, hSξ hsU.2.2⟩ = 1 := Subtype.ext (by simp [hsU.2.1])
            rw [this, map_one]
          have hm1 : (⟨b, hb'⟩ : L.baseChangePoint ξ) ∈ IsLocalRing.maximalIdeal (L.baseChangePoint ξ) := (IsLocalRing.mem_maximalIdeal _).2 hnb
          have hm2 : (⟨b - L.incl s, (L.baseChangePoint ξ).sub_mem hb' (hup hsm)⟩ : L.baseChangePoint ξ) ∈ IsLocalRing.maximalIdeal (L.baseChangePoint ξ) := by
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hBo.isU_iff]; exact hn.2
          have heq : toBaseChangePoint L ξ ⟨s, hSξ hs⟩ = ⟨b, hb'⟩ - ⟨b - L.incl s, (L.baseChangePoint ξ).sub_mem hb' (hup hsm)⟩ :=
            Subtype.ext (by show L.incl s = b - (b - L.incl s); ring)
          have h3 := (IsLocalRing.mem_maximalIdeal _).1 (Ideal.sub_mem _ hm1 hm2)
          rw [← heq] at h3
          exact h3 hsU'
        obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hbU
        have hyv : (y : A.K) = (b : A.K)⁻¹ := by
          have h0 := congrArg Subtype.val hy
          have h0' : (b : A.K) * (y : A.K) = 1 := h0
          exact (eq_inv_of_mul_eq_one_right h0')
        have hmem : (b : A.K)⁻¹ ∈ L.baseChangePoint ξ := hyv ▸ y.2
        refine ⟨hmem, ?_⟩
        have hy' : (⟨(b : A.K)⁻¹, hmem⟩ : L.baseChangePoint ξ) = y := Subtype.ext hyv.symm
        have hρy : ρo ⟨b, hb'⟩ * ρo y = 1 := by rw [← map_mul, hy, map_one]
        rw [hy', eq_inv_of_mul_eq_one_right hρy, e]
        have hsinv : ρ ⟨s⁻¹, hSξ hsU.2.2⟩ = (ρ ⟨s, hSξ hs⟩)⁻¹ := by
          refine eq_inv_of_mul_eq_one_right ?_
          rw [← map_mul]
          have : (⟨s, hSξ hs⟩ : ξ) * ⟨s⁻¹, hSξ hsU.2.2⟩ = 1 := Subtype.ext (by simp [hsU.2.1])
          rw [this, map_one]
        rw [← hsinv]
        exact himR _ hsU.2.2
    | algebraMap c =>
      refine ⟨(L.baseChangePoint ξ).algebraMap_mem c, ?_⟩
      rw [show (⟨algebraMap g.vE.integer A.K c, (L.baseChangePoint ξ).algebraMap_mem c⟩ : L.baseChangePoint ξ) = algebraMap g.vE.integer (L.baseChangePoint ξ) c from rfl,
        hUp.const]
      exact R'.algebraMap_mem _
    | add x y hx hy h1 h2 =>
      obtain ⟨hx', e1⟩ := h1
      obtain ⟨hy', e2⟩ := h2
      refine ⟨(L.baseChangePoint ξ).add_mem hx' hy', ?_⟩
      have : (⟨x + y, (L.baseChangePoint ξ).add_mem hx' hy'⟩ : L.baseChangePoint ξ) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [this, RingHom.map_add]
      exact R'.add_mem e1 e2
    | mul x y hx hy h1 h2 =>
      obtain ⟨hx', e1⟩ := h1
      obtain ⟨hy', e2⟩ := h2
      refine ⟨(L.baseChangePoint ξ).mul_mem hx' hy', ?_⟩
      have : (⟨x * y, (L.baseChangePoint ξ).mul_mem hx' hy'⟩ : L.baseChangePoint ξ) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
      rw [this, map_mul]
      exact R'.mul_mem e1 e2
  have hR₁eq : R₁ = L.baseChangePoint (L.restrictSubalgebra R₁) := hPt
  refine ⟨R₁, hR₁, fun x hx => (hkey x (hR₁eq ▸ hx)).1, fun f hf => ?_, hSR, fun m hm i hi => ?_⟩
  · obtain ⟨hx, e⟩ := hkey f (hR₁eq ▸ hf)
    exact e
  · have hle := hDS A L 𝔰 h.ok h.mod R (h.op.1 hRY) (L.restrictSubalgebra R₁) ⟨R₁, hR₁, rfl⟩ hdom m hm i hi
    have hch : IsChartDefinedOverForm L (m.A i) := (h.ok.pres m hm i).1
    have hAR : m.A i ≤ R₁ := by
      rw [hch, hR₁eq]
      exact (baseChangeSubalgebra_mono hle).trans (fun x hx => Algebra.subset_adjoin (Or.inl hx))
    exact hVo.chart_mem A.F.var (m.chart i).2.1 hR₁ hAR
end

end Desingularization.SemistableReduction.LevelIdeals
