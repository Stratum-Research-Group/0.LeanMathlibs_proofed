import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelGoodLocus
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LogChartFace
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SaturationNormalEtale
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
noncomputable section
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K]

def spanIdeal (R : Subalgebra vk.integer K) (T : Set K) : Ideal R := (Submodule.span R T).comap (Algebra.linearMap R K)

theorem mem_spanIdeal {R : Subalgebra vk.integer K} {T : Set K} {x : R} : x ∈ spanIdeal R T ↔ (x : K) ∈ span R T := Iff.rfl

theorem isUnitIn_mul_iff {R : Subalgebra vk.integer K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) : IsUnitIn R (a * b) ↔ IsUnitIn R a ∧ IsUnitIn R b := by
  constructor
  · rintro ⟨-, h0, hi⟩
    have ha0 : a ≠ 0 := left_ne_zero_of_mul h0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul h0
    refine ⟨⟨ha, ha0, ?_⟩, ⟨hb, hb0, ?_⟩⟩
    · have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
      rw [this]; exact R.mul_mem hb hi
    · have : b⁻¹ = a * (a * b)⁻¹ := by field_simp
      rw [this]; exact R.mul_mem ha hi
  · rintro ⟨⟨-, ha0, hai⟩, ⟨-, hb0, hbi⟩⟩
    exact ⟨R.mul_mem ha hb, mul_ne_zero ha0 hb0, by rw [mul_inv]; exact R.mul_mem hai hbi⟩

theorem mem_span_of_subalgebra_le {A R : Subalgebra vk.integer K} (h : A ≤ R) {T : Set K} {x : K} (hx : x ∈ span A T) :
    x ∈ span R T := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => exact Submodule.smul_mem _ (⟨(r : K), h r.2⟩ : R) hx

theorem mem_span_of_subset {R : Subalgebra vk.integer K} {T U : Set K} (h : T ⊆ U) {x : K} (hx : x ∈ span R T) : x ∈ span R U :=
  Submodule.span_mono h hx

theorem mul_mem_span_of_mem_subalgebra {R : Subalgebra vk.integer K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ span R T) :
    r * x ∈ span R T := Submodule.smul_mem _ (⟨r, hr⟩ : R) hx

theorem self_le_localizationAt (R : Subalgebra vk.integer K) (p : Ideal R) : R ≤ localizationAt R p :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt_of_not_mem {R : Subalgebra vk.integer K} {p : Ideal R} {b : R} (hb : b ∉ p) : (b : K)⁻¹ ∈ localizationAt R p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

variable [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_mul_eq_of_mem_nonunitsIn_localizationAt {A : Subalgebra vk.integer K} {P : Ideal A} (hP : P.IsPrime) {x : K}
    (hx : x ∈ nonunitsIn (localizationAt A P)) : ∃ a b : A, b ∉ P ∧ a ∈ P ∧ x * b = a := by
  obtain ⟨a, b, hb, h⟩ := DiscreteBaseLocalization.exists_mul_eq_of_mem_localizationAt hP hx.1
  refine ⟨a, b, hb, ?_, h⟩
  by_contra ha
  apply hx.2
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact ha (by rw [show a = 0 from Subtype.ext (by rw [← h]; simp)]; exact P.zero_mem)
  refine ⟨hx.1, hx0, ?_⟩
  have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
  have : x⁻¹ = (b : K) * (a : K)⁻¹ := by rw [← h]; field_simp
  rw [this]
  exact Subalgebra.mul_mem _ (self_le_localizationAt A P b.2) (inv_mem_localizationAt_of_not_mem ha)

theorem mem_nonunitsIn_localizationAt_of_mem {A : Subalgebra vk.integer K} {P : Ideal A} (hP : P.IsPrime) {a : A} (ha : a ∈ P) :
    (a : K) ∈ nonunitsIn (localizationAt A P) := by
  refine ⟨self_le_localizationAt A P a.2, fun ⟨_, hx0, hi⟩ => ?_⟩
  obtain ⟨a'', b'', hb'', h''⟩ := DiscreteBaseLocalization.exists_mul_eq_of_mem_localizationAt hP hi
  have : a * a'' = b'' := Subtype.ext (by
    push_cast; rw [← h'']; field_simp)
  exact hb'' (this ▸ P.mul_mem_right a'' ha)

theorem monomialTerm_mul {r : ℕ} (e : Fin r → Kˣ) (p q : k × (Fin r → ℤ)) :
    monomialTerm e (p.1 * q.1, p.2 + q.2) = monomialTerm e p * monomialTerm e q := by
  simp only [monomialTerm, map_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]; ring

theorem monomialTerm_one {r : ℕ} (e : Fin r → Kˣ) : monomialTerm e ((1 : k), (0 : Fin r → ℤ)) = 1 := by
  simp [monomialTerm]

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

def nonUnitFaceTerms (L : FunctionFieldFormOver g B K) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (R : Subalgebra L.valuation.integer L.FormField) : Set L.FormField :=
  {x | ∃ q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ unitFace L t e R, x = monomialTerm e q}

variable (L : FunctionFieldFormOver g B K) {A' : Subalgebra L.valuation.integer L.FormField} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ}
  {z : Fin s → L.FormField}

theorem monomialTerm_mem_of_le_of_isLogChartWith (hA : IsLogChartWith L A' t e z) {R : Subalgebra L.valuation.integer L.FormField} (hAR : A' ≤ R)
    {q : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoid L.toDiscreteSubfieldOver t) : monomialTerm e q ∈ R := by
  obtain ⟨-, -, ⟨hPA, -⟩, -⟩ := hA
  exact hAR (hPA (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents.monomialTerm_mem_monoidTermAlgebra (vk := L.valuation) e z (Fin.elim0 : Fin 0 → L.FormField) hq))

theorem uniformizerForm_mem_monomialsAtPoint (R : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ monomialsAtPoint L R := by
  have hpR : L.uniformizerForm ∈ R := R.algebraMap_mem (⟨L.subfieldUniformizer, le_of_lt L.lt⟩ : L.valuation.integer)
  have hp0 : L.uniformizerForm ≠ 0 := by
    unfold FunctionFieldFormOver.uniformizerForm
    rw [Ne, map_eq_zero]
    exact fun h => L.ne (congrArg Subtype.val h)
  refine ⟨hpR, hp0, fun f hf => ?_⟩
  have hfR : f ∈ R := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    exact R.mul_mem a.2 hpR
  exact ⟨hfR, 1, by rw [pow_one]; exact hf⟩

theorem monomialTerm_mem_monomialsAtPoint (hA : IsLogChartWith L A' t e z) {S : Subalgebra L.valuation.integer L.FormField} (hAS : A' ≤ S)
    {q : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t) : monomialTerm e q ∈ monomialsAtPoint L S := by
  obtain ⟨n, hn⟩ := exists_uniformizer_pow_mul_mem_polytopeMonoid L.toDiscreteSubfieldOver t (q.1⁻¹, -q.2)
  have hq0 : q.1 ≠ 0 := hq.2
  have key : monomialTerm e q * monomialTerm e (L.subfieldUniformizer ^ n * q.1⁻¹, -q.2) = L.uniformizerForm ^ n := by
    rw [← monomialTerm_mul]
    have : ((q.1 * (L.subfieldUniformizer ^ n * q.1⁻¹), q.2 + -q.2) : L.E × (Fin r → ℤ)) = (L.subfieldUniformizer ^ n * 1, 0) := by
      ext
      · simp only; field_simp
      · simp
    rw [this]
    have h := monomialTerm_subfieldUniformizer_pow_mul L e ((1 : L.E), (0 : Fin r → ℤ)) n
    rw [monomialTerm_one] at h
    simp only [mul_one] at h ⊢
    exact h
  have hT := monomialTerm_mem_of_le_of_isLogChartWith L hA hAS hq.1
  have hT' := monomialTerm_mem_of_le_of_isLogChartWith L hA hAS hn
  refine ⟨hT, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq0, fun f hf => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
  have hpR : L.uniformizerForm ∈ S := S.algebraMap_mem (⟨L.subfieldUniformizer, le_of_lt L.lt⟩ : L.valuation.integer)
  refine ⟨S.mul_mem a.2 hpR, n, Submodule.mem_span_singleton.2 ⟨⟨(a : L.FormField) ^ n * monomialTerm e (L.subfieldUniformizer ^ n * q.1⁻¹, -q.2),
    S.mul_mem (S.pow_mem a.2 n) hT'⟩, ?_⟩⟩
  rw [Subalgebra.smul_def, smul_eq_mul, Subalgebra.smul_def, smul_eq_mul, mul_pow, ← key]; ring

theorem isFace_unitFace_of_isLogChartWith (hA : IsLogChartWith L A' t e z) {R : Subalgebra L.valuation.integer L.FormField} (hAR : A' ≤ R) :
    IsFace L.toDiscreteSubfieldOver t (unitFace L t e R) := by
  have h1 : ((1 : L.E), (0 : Fin r → ℤ)) ∈ polytopeMonoid L.toDiscreteSubfieldOver t := by
    show ((((1 : L.E) : g.Eb)), (0 : Fin r → ℤ)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
    rw [OneMemClass.coe_one]; exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid
  refine ⟨fun q hq => hq.1, ⟨⟨h1, one_ne_zero⟩, by rw [monomialTerm_one]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩⟩, ?_⟩
  intro q hq q' hq'
  have hm : (q.1 * q'.1, q.2 + q'.2) ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t := by
    refine ⟨?_, mul_ne_zero hq.2 hq'.2⟩
    show ((((q.1 * q'.1 : L.E)) : g.Eb), q.2 + q'.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
    rw [MulMemClass.coe_mul]; exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hq.1 hq'.1
  show (_ ∧ IsUnitIn R (monomialTerm e (q.1 * q'.1, q.2 + q'.2))) ↔ (_ ∧ IsUnitIn R (monomialTerm e q)) ∧ (_ ∧ IsUnitIn R (monomialTerm e q'))
  rw [monomialTerm_mul, isUnitIn_mul_iff (monomialTerm_mem_of_le_of_isLogChartWith L hA hAR hq.1) (monomialTerm_mem_of_le_of_isLogChartWith L hA hAR hq'.1)]
  exact ⟨fun h => ⟨⟨hq, h.2.1⟩, ⟨hq', h.2.2⟩⟩, fun h => ⟨hm, h.1.2, h.2.2⟩⟩

end

end Desingularization.SemistableReduction.LevelIdeals
