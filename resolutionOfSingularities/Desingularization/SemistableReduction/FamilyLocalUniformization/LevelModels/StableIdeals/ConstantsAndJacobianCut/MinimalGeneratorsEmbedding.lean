import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.ResidueMapDescent
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.CoefficientMinors
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.FunctionFieldFormExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_span_of_valuationSubalgebra_le {A R : Subalgebra g.vE.integer K} (h : A ≤ R) (T : Set K) {x : K} (hx : x ∈ Submodule.span A T) :
    x ∈ Submodule.span R T := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Submodule.smul_mem _ (⟨r, h r.2⟩ : R) hx

theorem add_mem_nonUnits {ξ : Subalgebra g.vE.integer K} (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ) {a b : K} (ha : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) (hb : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) :
    a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
  rw [← (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).nonU_add hl]
  exact Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)

theorem zero_mem_nonUnits (ξ : Subalgebra g.vE.integer K) : (0 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩

theorem sum_mem_nonUnits {ξ : Subalgebra g.vE.integer K} (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ) {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) :
    ∑ i ∈ s, f i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ :=
  Finset.sum_induction f (· ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) (fun _ _ ha hb => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.add_mem_nonUnits hl ha hb) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.zero_mem_nonUnits ξ) hf

variable {ResField : Type u} [Field ResField] [Algebra g.Eb ResField] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g ResField) {ξ : Subalgebra g.vE.integer K}
  (ρ : ξ →ₐ[g.vE.integer] ResField) (ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField)

theorem isLevelIdeal_nonUnits_of_chart (hE : L.E = LT.E) (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) (tie : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs) {A : Subalgebra g.vE.integer K}
    (hA : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (hAξ : A ≤ ξ) : Desingularization.SemistableReduction.LevelSubrings.IsIdealDefinedOver L A {x | x ∈ A ∧ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ} := by
  let φ : A →ₐ[g.vE.integer] (⊤ : Subalgebra g.vE.integer ResField) :=
    (ρ.comp (Subalgebra.inclusion hAξ)).codRestrict ⊤ (fun _ => Algebra.mem_top)
  have h := Desingularization.SemistableReduction.LevelSubrings.kernelIdealDefinedOver kk g K ResField L LT hE A ⊤ φ hA (fun x => ⟨ρs ⟨x, hAξ x.2⟩, tie _⟩)
  have he : {x | x ∈ A ∧ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ} = {x | ∃ h : x ∈ A, φ ⟨x, h⟩ = 0} := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Subtype.ext ((hρ.2 ⟨x, hAξ h1⟩).2 h2.2)⟩
    · rintro ⟨h1, h0⟩
      exact ⟨h1, hAξ h1, (hρ.2 ⟨x, hAξ h1⟩).1 (congrArg Subtype.val h0)⟩
  rw [he]; exact h

theorem cl_eq_upIdeal_cl_of_le (hE : L.E = LT.E) (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) (tie : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs) {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hX : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L X)
    (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) (hRξ : R ≤ ξ) :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R = L.spanImage R (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (L.comapSubalgebra ξ) (L.comapSubalgebra R)) := by
  obtain ⟨s, -, hs, rfl⟩ := hX
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hR
  obtain ⟨-, hAR, hfr⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).spec_iff.1 hRA
  have hlev := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLevelIdeal_nonUnits_of_chart L LT ρ ρs hE hρ tie (hs A hAs).2 (hAR.trans hRξ)
  apply Set.Subset.antisymm
  · rintro f ⟨hfR, hfξ⟩
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr f hfR
    have haN : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
      have := Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn_of_mem_of_mem_nonunitsIn ξ (hRξ hbU.1) (hfξ hRξ)
      rwa [mul_div_cancel₀ _ hbU.2.1] at this
    have h1 := (Desingularization.SemistableReduction.LevelSubrings.mem_iff_mem_span_comapSet_of_isIdealDefinedOver hlev a).1 ⟨ha, haN⟩
    have h2 : a ∈ Submodule.span R (L.incl '' Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (L.comapSubalgebra ξ) (L.comapSubalgebra R)) := by
      refine Submodule.span_mono (Set.image_mono ?_) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_of_valuationSubalgebra_le hAR _ h1)
      rintro x ⟨hxA, hxN⟩
      exact ⟨hAR hxA, fun _ => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff L ξ x).2 hxN⟩
    have h3 := Submodule.smul_mem _ (⟨b⁻¹, hbU.2.2⟩ : R) h2
    rw [Subalgebra.smul_def, smul_eq_mul] at h3
    rw [div_eq_inv_mul]; exact h3
  · intro f hf
    refine Desingularization.SemistableReduction.LevelSubrings.mem_of_mem_span_of_subset R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R) _ ⟨R.zero_mem, fun _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.zero_mem_nonUnits ξ⟩ ?_ ?_ ?_ f hf
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
      exact ⟨R.add_mem hx hy, fun h => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.add_mem_nonUnits hl (hx' h) (hy' h)⟩
    · rintro r hr x ⟨hx, hx'⟩
      exact ⟨R.mul_mem hr hx, fun h => Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn_of_mem_of_mem_nonunitsIn ξ (h hr) (hx' h)⟩
    · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨hx, fun _ => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff L ξ x).1 (hx' fun z hz => hRξ hz)⟩

theorem exists_linearIndepOverSubfield_repr_of_isChartDefinedOver {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) {m : ℕ} (α : Fin m → K) (hα : ∀ l, α l ∈ A) :
    ∃ (N : ℕ) (e : Fin N → g.Eb) (β : Fin m → Fin N → L.formField), (∀ j, g.vE (e j) ≤ 1) ∧ Desingularization.SemistableReduction.LevelSubrings.LinearIndepOverSubfield L.toDiscretelyValuedSubfield e ∧ (∀ l j, β l j ∈ L.comapSubalgebra A) ∧
      ∀ l, α l = ∑ j, algebraMap g.Eb K (e j) * L.incl (β l j) := by
  have h1 := fun l => Desingularization.SemistableReduction.LevelSubrings.exists_sum_embedding_of_mem_of_isIdealDefinedOver hA (Desingularization.SemistableReduction.LevelSubrings.isIdealDefinedOver_self L A) (hα l)
  choose n cc u hcc hu hsum using h1
  let eq := finSigmaFinEquiv (n := n)
  obtain ⟨m', e, a, -, heb, hind, haE, hca⟩ := Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne kk g L.toDiscretelyValuedSubfield _ (fun i => cc (eq.symm i).1 (eq.symm i).2) (fun i => hcc _ _)
  choose a' ha' using fun i j => L.base (a i j) (haE i j).1
  refine ⟨m' + 1, e, fun l j => ∑ p, a' (eq ⟨l, p⟩) j * u l p, heb, hind, fun l j => ?_, fun l => ?_⟩
  · exact Desingularization.SemistableReduction.LevelSubrings.sum_mul_mem_comapSet L A (A : Set K) (Desingularization.SemistableReduction.LevelSubrings.isIdealDefinedOver_self L A) (fun p => a' (eq ⟨l, p⟩) j)
      (fun p => ⟨a (eq ⟨l, p⟩) j, (haE _ j).1, (haE _ j).2, ha' _ j⟩) (u l) (hu l)
  · rw [hsum l]
    refine Desingularization.SemistableReduction.LevelSubrings.sum_algebraMap_mul_embedding_eq_of_coeff_eq_sum L (cc l) (fun p j => a (eq ⟨l, p⟩) j) (fun p j => a' (eq ⟨l, p⟩) j) (fun p j => ha' _ j) e (fun p => ?_) (u l)
    have := hca (eq ⟨l, p⟩)
    rw [eq.symm_apply_apply] at this
    exact this

theorem exists_common_denominator {A ξ : Subalgebra g.vE.integer K} (hloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf A ξ) {m : ℕ} (a : Fin m → K) (ha : ∀ l, a l ∈ ξ) :
    ∃ b ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ b ∧ ∀ l, b * a l ∈ A := by
  classical
  have : ∀ s : Finset (Fin m), ∃ b ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ b ∧ ∀ l ∈ s, b * a l ∈ A := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, A.one_mem, ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩, fun l hl => by cases hl⟩
    | insert t s _ ih =>
      obtain ⟨b, hb, hbU, hbs⟩ := ih
      obtain ⟨x, hx, d, hd, hdU, hxd⟩ := hloc.2 (a t) (ha t)
      refine ⟨b * d, A.mul_mem hb hd, ⟨ξ.mul_mem hbU.1 hdU.1, mul_ne_zero hbU.2.1 hdU.2.1, by rw [mul_inv]; exact ξ.mul_mem hbU.2.2 hdU.2.2⟩, ?_⟩
      intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [hxd, mul_assoc, mul_div_cancel₀ _ hdU.2.1]; exact A.mul_mem hb hx
      · rw [mul_right_comm]; exact A.mul_mem (hbs l hl) hd
  obtain ⟨b, hb, hbU, h⟩ := this Finset.univ
  exact ⟨b, hb, hbU, fun l => h l (Finset.mem_univ l)⟩

theorem mem_nonunitsIn_of_sum_mul_embedding_eq_zero {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hX : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L X) (hξ : ξ ∈ X) {c : ℕ} {ys : Fin c → L.formField} (hys : Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem (L.comapSubalgebra ξ) ys)
    (a : Fin c → K) (ha : ∀ l, a l ∈ ξ) (h0 : ∑ l, a l * L.incl (ys l) = 0) (l : Fin c) : a l ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
  obtain ⟨s, -, hs, rfl⟩ := hX
  obtain ⟨A, hAs, hξA⟩ := Set.mem_iUnion₂.1 hξ
  obtain ⟨hl, hloc⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).spec_iff.1 hξA
  obtain ⟨b, hb, hbU, hba⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_common_denominator hloc a ha
  obtain ⟨N, e, β, he, hind, hβ, hrep⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_linearIndepOverSubfield_repr_of_isChartDefinedOver L (hs A hAs).2 (fun l => b * a l) hba
  have hrel : ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ l, β l j * ys l) = 0 := by
    have h1 : ∑ l, (b * a l) * L.incl (ys l) = 0 := by
      simp only [mul_assoc]; rw [← Finset.mul_sum, h0, mul_zero]
    rw [← h1]
    simp only [hrep, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hz := Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm kk g K L N e _ hind hrel
  have hβN : ∀ j l, β l j ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra ξ) := fun j =>
    hys.2 (fun l => β l j) (fun l => hloc.1 (hβ l j)) (by rw [hz j]; exact Submodule.zero_mem _)
  have h2 : b * a l ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
    rw [hrep l]
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sum_mem_nonUnits hl _ _ fun j _ => Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn_of_mem_of_mem_nonunitsIn ξ ?_ ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff L ξ _).1 (hβN j l))
    exact ξ.algebraMap_mem (⟨e j, he j⟩ : g.vE.integer)
  have h3 := Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn_of_mem_of_mem_nonunitsIn ξ hbU.2.2 h2
  rwa [← mul_assoc, inv_mul_cancel₀ hbU.2.1, one_mul] at h3

theorem isMinimalGeneratingSystem_embedding (hE : L.E = LT.E) (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) (tie : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs) {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hX : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L X)
    (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ) (hξ : ξ ∈ X) {c : ℕ} {ys : Fin c → L.formField} (hys : Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem (L.comapSubalgebra ξ) ys) :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ (fun l => L.incl (ys l)) := by
  have hgen : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ (Set.range fun l => L.incl (ys l)) := by
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.cl_eq_upIdeal_cl_of_le L LT ρ ρs hE hρ tie hX hl hξ le_rfl
    apply Set.Subset.antisymm
    · intro f hf
      have h2 : f ∈ L.spanImage ξ (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (L.comapSubalgebra ξ) (L.comapSubalgebra ξ)) := by rw [← h1]; exact ⟨hf.1, fun _ => hf⟩
      refine (Submodule.span_le.2 ?_ : Submodule.span ξ (L.incl '' Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (L.comapSubalgebra ξ) (L.comapSubalgebra ξ)) ≤ _) h2
      rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
      have hx' := hx le_rfl
      rw [hys.1] at hx'
      obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx'
      rw [map_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      have := Submodule.smul_mem (Submodule.span ξ (Set.range fun l => L.incl (ys l))) (L.comapSubalgebraHom ξ (w l)) (Submodule.subset_span ⟨l, rfl⟩)
      rw [Subalgebra.smul_def, smul_eq_mul] at this
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; exact this
    · intro f hf
      refine Desingularization.SemistableReduction.LevelSubrings.mem_of_mem_span_of_subset ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.zero_mem_nonUnits ξ) (fun x hx y hy => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.add_mem_nonUnits hl hx hy) (fun r hr x hx => Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn_of_mem_of_mem_nonunitsIn ξ hr hx) ?_ f hf
      rintro _ ⟨l, rfl⟩
      refine (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff L ξ _).1 ?_
      rw [hys.1]; exact Submodule.subset_span ⟨l, rfl⟩
  refine ⟨hgen, fun w hw hmem => ?_⟩
  have key : ∀ z ∈ (Submodule.span ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) * Submodule.span ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) : Submodule ξ K),
      ∃ h : Fin c → K, (∀ l, h l ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) ∧ z = ∑ l, h l * L.incl (ys l) := by
    intro z hz
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem m hm n hn =>
      have hm' : m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by rw [← (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).nonU_add hl]; exact hm
      have hn' : n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by rw [← (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).nonU_add hl]; exact hn
      rw [hgen] at hn'
      obtain ⟨q, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hn'
      refine ⟨fun l => (q l : K) * m, fun l => Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn_of_mem_of_mem_nonunitsIn ξ (q l).2 hm', ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [Subalgebra.smul_def, smul_eq_mul]; ring
    | add x _ y _ hx hy =>
      obtain ⟨h, hh, rfl⟩ := hx
      obtain ⟨h', hh', rfl⟩ := hy
      exact ⟨fun l => h l + h' l, fun l => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.add_mem_nonUnits hl (hh l) (hh' l), by simp only [add_mul, Finset.sum_add_distrib]⟩
  obtain ⟨h, hh, he⟩ := key _ hmem
  intro l
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonunitsIn_of_sum_mul_embedding_eq_zero L hX hξ hys (fun l => w l - h l) (fun l => ξ.sub_mem (hw l) (hh l).1)
    (by simp only [sub_mul, Finset.sum_sub_distrib]; rw [he, sub_self]) l
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.add_mem_nonUnits hl h1 (hh l)
  rwa [sub_add_cancel] at this
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
