import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialsAtPoint
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.TwistedNorm
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.TermMonomialIdealFace
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
open scoped BigOperators NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FacePrimeLocalization

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

private theorem pow_mem_polytopeMonoid {r m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {q : g.Eb × (Fin r → ℤ)} (hq : q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) (n : ℕ) :
    ((q.1 ^ n, n • q.2) : g.Eb × (Fin r → ℤ)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t := by
  rw [mem_polytopeMonoid_iff_monomialTermValuation_le_one]
  intro s
  rw [monomialTermValuation_pow]
  exact pow_le_one₀ zero_le (monomialTermValuation_le_one hq s)

private theorem pow_mem_of_isFace {L : DiscreteSubfieldOver g B} {r m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {F' : Set (L.E × (Fin r → ℤ))} (hF : IsFace L t F')
    {f : L.E × (Fin r → ℤ)} (hf : f ∈ F') (n : ℕ) : ((f.1 ^ n, n • f.2) : L.E × (Fin r → ℤ)) ∈ F' := by
  induction n with
  | zero => simpa using hF.2.1
  | succ n ih =>
    have := (hF.2.2 _ (hF.1 ih) _ (hF.1 hf)).2 ⟨ih, hf⟩
    rwa [← pow_succ, ← succ_nsmul] at this

theorem eq_polytopeMonoidNonzero_or_exists_vertices_of_isFace (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (F' : Set (L.E × (Fin r → ℤ))) (hF : IsFace L t F') :
    F' = polytopeMonoidNonzero L t ∨ ∃ I : Finset (Fin m),
      F' = {q | q ∈ polytopeMonoidNonzero L t ∧ ∀ s ∈ I, g.vE ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) = 1} := by
  classical
  have : IsAlgClosed g.Eb := g.ground.1
  obtain ⟨hsub, h1, hface⟩ := hF
  have hpi0 : L.subfieldUniformizer ≠ 0 := fun h => L.ne (congrArg Subtype.val h)
  have hpiM : ((L.subfieldUniformizer, (0 : Fin r → ℤ)) : L.E × (Fin r → ℤ)) ∈ polytopeMonoidNonzero L t :=
    ⟨PolytopeMonoid.const_mem_polytopeMonoid (vk := g.vE) (c := L.ϖ) L.lt.le, hpi0⟩
  by_cases hπ : ((L.subfieldUniformizer, (0 : Fin r → ℤ)) : L.E × (Fin r → ℤ)) ∈ F'
  · left
    refine Set.Subset.antisymm hsub fun q hq => ?_
    obtain ⟨M, hM⟩ := exists_pow_mul_mem_polytopeMonoid (vk := g.vE) t L.lt (((q.1⁻¹ : L.E) : g.Eb), -q.2)
    have hq' : ((L.subfieldUniformizer ^ M * q.1⁻¹, -q.2) : L.E × (Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := by
      refine ⟨?_, mul_ne_zero (pow_ne_zero _ hpi0) (inv_ne_zero hq.2)⟩
      change ((((L.subfieldUniformizer ^ M * q.1⁻¹ : L.E) : L.E) : g.Eb), -q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
      have : (((L.subfieldUniformizer ^ M * q.1⁻¹ : L.E) : L.E) : g.Eb) = L.ϖ ^ M * ((q.1⁻¹ : L.E) : g.Eb) := by push_cast; rfl
      rw [this]; exact hM
    have hp := pow_mem_of_isFace ⟨hsub, h1, hface⟩ hπ M
    refine ((hface q hq _ hq').1 ?_).1
    have e : ((q.1 * (L.subfieldUniformizer ^ M * q.1⁻¹), q.2 + -q.2) : L.E × (Fin r → ℤ)) = (L.subfieldUniformizer ^ M, M • (0 : Fin r → ℤ)) := by
      refine Prod.ext ?_ (by simp)
      have := hq.2
      change q.1 * (L.subfieldUniformizer ^ M * q.1⁻¹) = L.subfieldUniformizer ^ M
      field_simp
    rw [e]; exact hp
  right
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      subst h0
      have hinv : ((L.subfieldUniformizer⁻¹, (0 : Fin r → ℤ)) : L.E × (Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := ⟨fun s => s.elim0, inv_ne_zero hpi0⟩
      refine hπ ((hface _ hpiM _ hinv).1 ?_).1
      have e : ((L.subfieldUniformizer * L.subfieldUniformizer⁻¹, (0 : Fin r → ℤ) + 0) : L.E × (Fin r → ℤ)) = (1, 0) := by
        rw [mul_inv_cancel₀ hpi0, add_zero]
      rw [e]; exact h1
    · exact h0
  let Fo : Set (g.Eb × (Fin r → ℤ)) := {q | q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t ∧ q.1 ≠ 0 ∧ ∃ q' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t, q'.1 ≠ 0 ∧
    ∃ f ∈ F', (f.1 : g.Eb) = q.1 * q'.1 ∧ f.2 = q.2 + q'.2}
  have hFo : IsPolytopeMonoidFace g.vE t Fo := by
    refine ⟨fun q hq => ⟨hq.1, hq.2.1⟩, ?_, ?_, ?_⟩
    · exact ⟨PolytopeMonoid.one_mem_polytopeMonoid, one_ne_zero, (1, 0), PolytopeMonoid.one_mem_polytopeMonoid, one_ne_zero, (1, 0), h1, by simp, by simp⟩
    · intro q hq q' hq' hq0 hq0'
      constructor
      · rintro ⟨-, -, q'', hq'', hq0'', f, hf, e1, e2⟩
        dsimp only at e1 e2
        exact ⟨⟨hq, hq0, _, PolytopeMonoid.mul_mem_polytopeMonoid hq' hq'', mul_ne_zero hq0' hq0'', f, hf, by rw [e1]; ring, by rw [e2]; exact add_assoc _ _ _⟩,
          ⟨hq', hq0', _, PolytopeMonoid.mul_mem_polytopeMonoid hq hq'', mul_ne_zero hq0 hq0'', f, hf, by rw [e1]; ring, by rw [e2]; exact add_right_comm _ _ _ |>.trans (by rw [add_comm q.2 q''.2, add_comm _ q'.2, add_comm q''.2 q.2])⟩⟩
      · rintro ⟨⟨-, -, a, ha, ha0, f, hf, e1, e2⟩, ⟨-, -, b, hb, hb0, f', hf', e1', e2'⟩⟩
        refine ⟨PolytopeMonoid.mul_mem_polytopeMonoid hq hq', mul_ne_zero hq0 hq0', _, PolytopeMonoid.mul_mem_polytopeMonoid ha hb, mul_ne_zero ha0 hb0, _,
          (hface f (hsub hf) f' (hsub hf')).2 ⟨hf, hf'⟩, ?_, ?_⟩
        · push_cast; rw [e1, e1']; ring
        · dsimp only; rw [e2, e2']; abel
    · rintro c ⟨hc, hc0, q', hq', hq0', f, hf, e1, e2⟩
      dsimp only at e1 e2
      have hc1 : g.vE c ≤ 1 := by simpa using hc ⟨0, hm0⟩
      refine le_antisymm hc1 (not_lt.1 fun hlt => hπ ?_)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff g.vE).2 L.ne)) hlt
      have hfn := pow_mem_of_isFace ⟨hsub, h1, hface⟩ hf n
      have hh : ((f.1 ^ n / L.subfieldUniformizer, n • f.2) : L.E × (Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := by
        refine ⟨?_, div_ne_zero (pow_ne_zero _ (hsub hf).2) hpi0⟩
        change ((((f.1 ^ n / L.subfieldUniformizer : L.E) : L.E) : g.Eb), n • f.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
        have hd : g.vE (c ^ n / L.ϖ) ≤ 1 := by
          rw [map_div₀, map_pow]
          exact div_le_one_of_le₀ hn.le zero_le
        have := PolytopeMonoid.mul_mem_polytopeMonoid (PolytopeMonoid.const_mem_polytopeMonoid (t := t) hd) (pow_mem_polytopeMonoid hq' n)
        have e : ((((f.1 ^ n / L.subfieldUniformizer : L.E) : L.E) : g.Eb), n • f.2) =
            ((c ^ n / L.ϖ * q'.1 ^ n, (0 : Fin r → ℤ) + n • q'.2) : g.Eb × (Fin r → ℤ)) := by
          refine Prod.ext ?_ (by dsimp only; rw [e2, zero_add, zero_add])
          have : (((f.1 ^ n / L.subfieldUniformizer : L.E) : L.E) : g.Eb) = (f.1 : g.Eb) ^ n / L.ϖ := by push_cast; rfl
          dsimp only
          rw [this, e1, mul_pow]; ring
        rw [e]; exact this
      refine ((hface _ hpiM _ hh).1 ?_).1
      have e : ((L.subfieldUniformizer * (f.1 ^ n / L.subfieldUniformizer), (0 : Fin r → ℤ) + n • f.2) : L.E × (Fin r → ℤ)) = (f.1 ^ n, n • f.2) := by
        rw [mul_div_cancel₀ _ hpi0, zero_add]
      rw [e]; exact hfn
  obtain ⟨I, hI, hchar, -⟩ := faceCutOutByVertices g.Eb g.vE r m t Fo hm0 hFo
  have hFF : ∀ q ∈ polytopeMonoidNonzero L t, (q ∈ F' ↔ (((q.1 : g.Eb), q.2) : g.Eb × (Fin r → ℤ)) ∈ Fo) := by
    intro q hq
    have hq0 : (q.1 : g.Eb) ≠ 0 := fun h => hq.2 (Subtype.ext h)
    constructor
    · intro hqF
      exact ⟨hq.1, hq0, (1, 0), PolytopeMonoid.one_mem_polytopeMonoid, one_ne_zero, q, hqF, by simp, by simp⟩
    · rintro ⟨-, -, q', hq', hq0', f, hf, e1, e2⟩
      dsimp only at e1 e2
      have hq'' : ((f.1 / q.1, f.2 - q.2) : L.E × (Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := by
        refine ⟨?_, div_ne_zero (hsub hf).2 hq.2⟩
        change ((((f.1 / q.1 : L.E) : L.E) : g.Eb), f.2 - q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
        have e : ((((f.1 / q.1 : L.E) : L.E) : g.Eb), f.2 - q.2) = q' := by
          refine Prod.ext ?_ (by dsimp only; rw [e2]; abel)
          have : (((f.1 / q.1 : L.E) : L.E) : g.Eb) = (f.1 : g.Eb) / (q.1 : g.Eb) := by push_cast; rfl
          dsimp only
          rw [this, e1, mul_div_cancel_left₀ _ hq0]
        rw [e]; exact hq'
      refine ((hface q hq _ hq'').1 ?_).1
      have e : ((q.1 * (f.1 / q.1), q.2 + (f.2 - q.2)) : L.E × (Fin r → ℤ)) = f := by
        refine Prod.ext ?_ (by dsimp only; abel)
        dsimp only
        rw [mul_div_cancel₀ _ hq.2]
      rw [e]; exact hf
  refine ⟨I, Set.ext fun q => ⟨fun hq => ⟨hsub hq, ?_⟩, fun ⟨hq, hI'⟩ => ?_⟩⟩
  · have hq0 : (q.1 : g.Eb) ≠ 0 := fun h => (hsub hq).2 (Subtype.ext h)
    exact (hchar _ (hsub hq).1 hq0).1 ((hFF q (hsub hq)).1 hq)
  · have hq0 : (q.1 : g.Eb) ≠ 0 := fun h => hq.2 (Subtype.ext h)
    exact (hFF q hq).2 ((hchar _ hq.1 hq0).2 hI')

theorem finite_setOf_isFace (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) : {F | IsFace L t F}.Finite := by
  refine ((Set.finite_range fun I : Finset (Fin m) =>
    {q | q ∈ polytopeMonoidNonzero L t ∧ ∀ s ∈ I, g.vE ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) = 1}).insert (polytopeMonoidNonzero L t)).subset ?_
  intro F hF
  rcases eq_polytopeMonoidNonzero_or_exists_vertices_of_isFace L t F hF with h | ⟨I, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨I, h.symm⟩
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldFormOver g B K} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ} {z : Fin s → L.FormField}
  {A' : Subalgebra L.valuation.integer L.FormField}

theorem logChartAlgebra_le (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hA' : IsLogChartWith L A' t e z) {R : Subalgebra L.valuation.integer L.FormField} (hR : R ∈ spec A') :
    logChartAlgebra L t e z ≤ R :=
  hA'.2.2.1.1.trans (hB.spec_iff.1 hR).2.1

theorem isFace_unitFace (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hA' : IsLogChartWith L A' t e z) {R : Subalgebra L.valuation.integer L.FormField} (hR : R ∈ spec A') :
    IsFace L.toDiscreteSubfieldOver t (unitFace L t e R) := by
  have hPR := logChartAlgebra_le hB hA' hR
  refine ⟨fun q hq => hq.1, ⟨MonomialIdealExponents.one_mem_polytopeMonoidNonzero, by rw [EtaleInclusionFlatness.monomialTerm_one]; exact VerticalResolutionHypotheses.isUnitIn_one R⟩, fun q hq q' hq' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hU := h.2
    rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul] at hU
    have hT := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq.2
    have hT' := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq'.2
    have hqR := hPR (MonomialIdealExponents.monomialTerm_mem_logChartAlgebra (z := z) hq.1)
    have hq'R := hPR (MonomialIdealExponents.monomialTerm_mem_logChartAlgebra (z := z) hq'.1)
    refine ⟨⟨hq, hqR, hT, ?_⟩, ⟨hq', hq'R, hT', ?_⟩⟩
    · have : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q)⁻¹ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q' * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q')⁻¹ := by field_simp
      rw [this]; exact R.mul_mem hq'R hU.2.2
    · have : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q')⁻¹ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q')⁻¹ := by field_simp
      rw [this]; exact R.mul_mem hqR hU.2.2
  · refine ⟨MonomialIdealExponents.mul_mem_polytopeMonoidNonzero hq hq', ?_⟩
    rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]; exact VerticalResolutionHypotheses.valuationRing_isUnitIn_mul h.1.2 h.2.2

noncomputable def facePrimeIdeal (L : FunctionFieldFormOver g B K) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (S : Subalgebra L.valuation.integer L.FormField) (F : Set (L.E × (Fin r → ℤ))) :
    Ideal S where
  carrier := {a | (a : L.FormField) ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F) S}
  add_mem' {a b} ha hb := by
    change (a : L.FormField) ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F) S at ha
    change (b : L.FormField) ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F) S at hb
    change (a : L.FormField) + b ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F) S
    exact Submodule.add_mem _ ha hb
  zero_mem' := by
    change (0 : L.FormField) ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F) S
    exact Submodule.zero_mem _
  smul_mem' c x hx := by
    change (x : L.FormField) ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F) S at hx
    change c • (x : L.FormField) ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F) S
    exact Submodule.smul_mem _ c hx

noncomputable def localizationAtFacePrime (L : FunctionFieldFormOver g B K) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (S : Subalgebra L.valuation.integer L.FormField) (F : Set (L.E × (Fin r → ℤ))) :
    Subalgebra L.valuation.integer L.FormField :=
  localizationAt S (facePrimeIdeal L t e S F)

theorem facePrimeIdeal_isPrime (hA' : IsLogChartWith L A' t e z) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ spec A') {F : Set (L.E × (Fin r → ℤ))}
    (hF : IsFace L.toDiscreteSubfieldOver t F) (hUF : unitFace L t e S ⊆ F) : (facePrimeIdeal L t e S F).IsPrime := by
  obtain ⟨h1, h2⟩ := logChartFaceIdealPrime _ g B K L A' r s m t e z hA' S hS F hF hUF
  refine ⟨fun h => h1 ?_, fun {a b} hab => ?_⟩
  · have hm := (Ideal.eq_top_iff_one _).1 h
    change (1 : L.FormField) ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F) S at hm
    exact hm
  · change (a : L.FormField) * b ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F) S at hab
    exact h2 a a.2 b b.2 hab

theorem self_le_localizationAtFacePrime {S : Subalgebra L.valuation.integer L.FormField} {F : Set (L.E × (Fin r → ℤ))} : S ≤ localizationAtFacePrime L t e S F :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem isUnitIn_localizationAtFacePrime_iff {S : Subalgebra L.valuation.integer L.FormField} {F : Set (L.E × (Fin r → ℤ))} (hP : (facePrimeIdeal L t e S F).IsPrime) (a : S) :
    IsUnitIn (localizationAtFacePrime L t e S F) (a : L.FormField) ↔ a ∉ facePrimeIdeal L t e S F := by
  constructor
  · rintro ⟨-, ha0, hai⟩ haP
    obtain ⟨c, d, hd, hcd⟩ := DiscreteBaseLocalization.exists_mul_eq_of_mem_localizationAt hP hai
    apply hd
    have : d = a * c := Subtype.ext (by
      show (d : L.FormField) = a * c
      rw [← hcd]; field_simp)
    rw [this]; exact (facePrimeIdeal L t e S F).mul_mem_right c haP
  · intro haP
    have ha0 : (a : L.FormField) ≠ 0 := fun h => haP (by rw [show a = 0 from Subtype.ext h]; exact (facePrimeIdeal L t e S F).zero_mem)
    exact ⟨self_le_localizationAtFacePrime a.2, ha0, DiscreteBaseLocalization.mem_localizationAt_of_mul_eq 1 a haP _ (by rw [inv_mul_cancel₀ ha0]; rfl)⟩

theorem le_localizationAtFacePrime_of_unitFace_subset (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hA' : IsLogChartWith L A' t e z) {S R' : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ spec A') (hR' : R' ∈ spec A')
    (hSR : S ≤ R') {F : Set (L.E × (Fin r → ℤ))} (hP : (facePrimeIdeal L t e S F).IsPrime) (hUF : unitFace L t e R' ⊆ F) : R' ≤ localizationAtFacePrime L t e S F := by
  have hA'S : A' ≤ S := (hB.spec_iff.1 hS).2.1
  have hloc := hB.spec_iff.1 (hB.mid hR' hA'S hSR)
  have hPR := logChartAlgebra_le hB hA' hR'
  have hPN : ∀ a : S, a ∈ facePrimeIdeal L t e S F → (a : L.FormField) ∈ nonunitsIn R' := by
    intro a ha
    have hsub : {x | ∃ q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F, x = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q} ⊆ nonunitsIn R' := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨hPR (MonomialIdealExponents.monomialTerm_mem_logChartAlgebra hq.1.1), fun hu => hq.2 (hUF ⟨hq.1, hu⟩)⟩
    change (a : L.FormField) ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F) S at ha
    have h1 : (a : L.FormField) ∈ span R' (nonunitsIn R') := Submodule.span_mono hsub (EtaleInclusionFlatness.mem_span_of_le hSR ha)
    rwa [hB.nonU_add hloc.1] at h1
  intro w hw
  obtain ⟨c, hc, d, hd, hdU, rfl⟩ := hloc.2.2 w hw
  have hdP : (⟨d, hd⟩ : S) ∉ facePrimeIdeal L t e S F := fun h => (hPN _ h).2 hdU
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (self_le_localizationAtFacePrime hc) ((isUnitIn_localizationAtFacePrime_iff hP ⟨d, hd⟩).2 hdP).2.2

theorem unitFace_localizationAtFacePrime_subset {S : Subalgebra L.valuation.integer L.FormField} {F : Set (L.E × (Fin r → ℤ))} (hP : (facePrimeIdeal L t e S F).IsPrime)
    (hPS : logChartAlgebra L t e z ≤ S) : unitFace L t e (localizationAtFacePrime L t e S F) ⊆ F := by
  intro q hq
  by_contra hqF
  have hmem : (⟨_, hPS (MonomialIdealExponents.monomialTerm_mem_logChartAlgebra (z := z) hq.1.1)⟩ : S) ∈ facePrimeIdeal L t e S F :=
    by
      change monomialTerm e q ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F) S
      exact Submodule.subset_span ⟨q, ⟨hq.1, hqF⟩, rfl⟩
  exact ((isUnitIn_localizationAtFacePrime_iff hP _).1 hq.2) hmem

theorem termExponents_eq_localizationAtFacePrime_unitFace (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hVr : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hA' : IsLogChartWith L A' t e z)
    {X' V' : ModelSpace L.valuation L.FormField} {J : IdealSheaf L.valuation L.FormField} (hX : IsSeparatedVariety X') (hV' : IsOpenSubspace V' X') (hJ : IsCoherentIdealSheaf V' J) (hA'X : spec A' ⊆ X')
    {S R' : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ spec A') (hR'V : R' ∈ V') (hSR : S ≤ R') (hmo : IsMonomialAt L J R') :
    MonomialIdealExponents.termExponents L t e (J R') = MonomialIdealExponents.termExponents L t e (J (localizationAtFacePrime L t e S (unitFace L t e R'))) := by
  have hA'S : A' ≤ S := (hB.spec_iff.1 hS).2.1
  have hR' : R' ∈ spec A' := hVr.chart_mem hX hA'X (hV'.1 hR'V) (hA'S.trans hSR)
  have hF := isFace_unitFace hB hA' hR'
  have hP := facePrimeIdeal_isPrime hA' hS hF (fun q hq => ⟨hq.1, VerticalResolutionHypotheses.valuationRing_isUnitIn_mono hSR hq.2⟩)
  set η := localizationAtFacePrime L t e S (unitFace L t e R') with hη
  have hR'η : R' ≤ η := le_localizationAtFacePrime_of_unitFace_subset hB hA' hS hR' hSR hP subset_rfl
  have hηS : η ∈ spec S := ⟨_, hP, rfl⟩
  have hηA' : η ∈ spec A' := hB.trans hS hηS
  have hηR' : η ∈ spec R' := (hVr.gen hX (hV'.1 hR'V)).2 ⟨hA'X hηA', hR'η⟩
  obtain ⟨affineChart, hA0, hR'A0, hA0V⟩ := hV'.2 R' hR'V
  have hηA0 : η ∈ spec affineChart := hB.trans hR'A0 hηR'
  obtain ⟨T, -, -, -, hT⟩ := hJ affineChart hA0 hA0V
  have hsp : span R' (J R') = J R' := by
    rw [hT R' hR'A0]
    show ((Submodule.span R' ((Submodule.span R' T : Submodule R' L.FormField) : Set L.FormField) : Submodule R' L.FormField) : Set L.FormField) = _
    rw [Submodule.span_eq]; rfl
  have hid := MonomialIdealExponents.isMonoidIdeal_termExponents hA' hB hR' hsp
  have heqR := MonomialIdealExponents.eq_monomialIdeal_termExponents hLM hA' hR' hsp hmo
  have hUη : unitFace L t e R' = unitFace L t e η :=
    le_antisymm (fun q hq => ⟨hq.1, VerticalResolutionHypotheses.valuationRing_isUnitIn_mono hR'η hq.2⟩) (unitFace_localizationAtFacePrime_subset hP (logChartAlgebra_le hB hA' hS))
  ext q
  constructor
  · rintro ⟨hq, hqJ⟩
    refine ⟨hq, ?_⟩
    rw [hT η hηA0]
    rw [hT R' hR'A0] at hqJ
    exact EtaleInclusionFlatness.mem_span_of_le hR'η hqJ
  · rintro ⟨hq, hqJ⟩
    refine ⟨hq, ?_⟩
    have hTm : T ⊆ monomialIdeal L e (MonomialIdealExponents.termExponents L t e (J R')) η := by
      intro w hw
      have hw' : w ∈ J R' := by rw [hT R' hR'A0]; exact Submodule.subset_span hw
      rw [heqR] at hw'
      exact EtaleInclusionFlatness.mem_span_of_le hR'η hw'
    rw [hT η hηA0] at hqJ
    have hq2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ monomialIdeal L e (MonomialIdealExponents.termExponents L t e (J R')) η := Submodule.span_le.2 hTm hqJ
    obtain ⟨u, hu, hqu⟩ := termMemMonomialIdealImpliesFace _ g B K L A' r s m t e z hA' η hηA' _ hid.1 hid.2 q hq hq2
    rw [← hUη] at hu
    have h1 := hqu.2
    rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul] at h1
    have hTu := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hu.1.2
    rw [← hsp]
    have h2 := Submodule.smul_mem (Submodule.span R' (J R')) (⟨_, hu.2.2.2⟩ : R') (Submodule.subset_span h1)
    have h3 : (⟨_, hu.2.2.2⟩ : R') • (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q := by
      show (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u)⁻¹ * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u) = _
      field_simp
    rwa [h3] at h2
end

theorem closeUpMonomialAtLogChartPoints_of_logChartMonomialsUnitTimesTerm (hLM : LogChartMonomialsUnitTimesTerm.{u}) : CloseUpMonomialAtLogChartPoints.{u} := by
  classical
  intro kk _ g B K _ _ L X' V' J hX hV' hJ S hS hlg hmono
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hVr : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation := varietyProperties_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  obtain ⟨A', ⟨r, s, m, t, e, z, hA'⟩, hSA', hA'X⟩ := hlg
  have hA'S : A' ≤ S := (hB.spec_iff.1 hSA').2.1
  let W : Set (Subalgebra L.valuation.integer L.FormField) := {R' | R' ∈ V' ∧ S ≤ R'}
  have hWA : ∀ R' ∈ W, R' ∈ spec A' := fun R' hR' => hVr.chart_mem hX hA'X (hV'.1 hR'.1) (hA'S.trans hR'.2)
  have hsp : ∀ R' ∈ V', span R' (J R') = J R' := by
    intro R' hR'
    obtain ⟨affineChart, hA0, hR'A0, hA0V⟩ := hV'.2 R' hR'
    obtain ⟨T, -, -, -, hT⟩ := hJ affineChart hA0 hA0V
    rw [hT R' hR'A0]
    show ((Submodule.span R' ((Submodule.span R' T : Submodule R' L.FormField) : Set L.FormField) : Submodule R' L.FormField) : Set L.FormField) = _
    rw [Submodule.span_eq]; rfl
  have hfin : (unitFace L t e '' W).Finite :=
    (FacePrimeLocalization.finite_setOf_isFace L.toDiscreteSubfieldOver t).subset (by rintro _ ⟨R', hR', rfl⟩; exact FacePrimeLocalization.isFace_unitFace hB hA' (hWA R' hR'))
  have hrep : ∀ F ∈ unitFace L t e '' W, ∃ R' ∈ W, unitFace L t e R' = F := fun F hF => hF
  choose! rep hrepW hrepF using hrep
  let Sg : Finset (Subalgebra L.valuation.integer L.FormField) := hfin.toFinset.image rep
  have hSgW : ∀ R ∈ Sg, R ∈ W := by
    intro R hR
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hR
    exact hrepW F (hfin.mem_toFinset.1 hF)
  have hkey : ∀ R' ∈ W, (S : Set L.FormField) ∩ J R' = (S : Set L.FormField) ∩ J (rep (unitFace L t e R')) := by
    intro R' hR'
    have hF : unitFace L t e R' ∈ unitFace L t e '' W := ⟨R', hR', rfl⟩
    have hRW := hrepW _ hF
    rw [MonomialIdealExponents.inter_eq_monomialIdeal_termExponents_of_le hLM hA' hB hSA' (hWA R' hR') hR'.2 (hsp R' hR'.1) (hmono R' hR'.1 hR'.2),
      MonomialIdealExponents.inter_eq_monomialIdeal_termExponents_of_le hLM hA' hB hSA' (hWA _ hRW) hRW.2 (hsp _ hRW.1) (hmono _ hRW.1 hRW.2),
      FacePrimeLocalization.termExponents_eq_localizationAtFacePrime_unitFace hLM hB hVr hA' hX hV' hJ hA'X hSA' hR'.1 hR'.2 (hmono R' hR'.1 hR'.2),
      FacePrimeLocalization.termExponents_eq_localizationAtFacePrime_unitFace hLM hB hVr hA' hX hV' hJ hA'X hSA' hRW.1 hRW.2 (hmono _ hRW.1 hRW.2), hrepF _ hF]
  obtain ⟨𝔠, h𝔠, heq⟩ := MonomialIdealExponents.exists_isMonoidIdeal_inter_finset_eq_monomialIdeal hLM hA' hSA' Sg J fun R hR =>
    ⟨hWA R (hSgW R hR), (hSgW R hR).2, hsp R (hSgW R hR).1, hmono R (hSgW R hR).1 (hSgW R hR).2⟩
  have hcl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' J S = monomialIdeal L e 𝔠 S := by
    rw [← heq]
    ext f
    constructor
    · intro hf
      exact ⟨hf.1, fun R hR => hf.2 R (hSgW R hR).1 (hSgW R hR).2⟩
    · intro hf
      refine ⟨hf.1, fun R' hR'V hSR' => ?_⟩
      have hR'W : R' ∈ W := ⟨hR'V, hSR'⟩
      have hmemSg : rep (unitFace L t e R') ∈ Sg := Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 ⟨R', hR'W, rfl⟩)
      have h1 : f ∈ (S : Set L.FormField) ∩ J (rep (unitFace L t e R')) := ⟨hf.1, hf.2 _ hmemSg⟩
      rw [← hkey R' hR'W] at h1
      exact h1.2
  exact MonomialIdealExponents.isMonomialAt_of_eq_monomialIdeal hA' hB hSA' h𝔠.1 hcl

end Desingularization.SemistableReduction.LevelIdeals.FacePrimeLocalization
