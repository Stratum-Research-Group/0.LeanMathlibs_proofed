import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CoherentLevelIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CellChartOfStratumDescent
import Desingularization.SemistableReduction.LevelModels.RationalCones.IdealExponentsDualCone
import Desingularization.SemistableReduction.LevelModels.RationalCones.RationalCone
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelBlowupOfCellCharts
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

open Classical in
noncomputable def verticalLevelIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (kI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) : Desingularization.LogRegularModels.IdealSheaf kk L.formField :=
  fun S => if h : ∃ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ S = L.comapSubalgebra R then L.comapSet (kI h.choose) else (S : Set L.formField)

theorem verticalLevelIdeal_comapSubalgebra_of_isVertical (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (kI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K)
    (hlev : ∀ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) {R : Subalgebra g.vE.integer K} (hR : R ∈ V) (hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal L V kI (L.comapSubalgebra R) = L.comapSet (kI R) := by
  classical
  have h : ∃ R' ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' ∧ L.comapSubalgebra R = L.comapSubalgebra R' := ⟨R, hR, hv, rfl⟩
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  have : h.choose = R := by
    generalize h.choose = R' at h1 h2 h3
    rw [hlev R' h1 h2, hlev R hR hv, h3]
  rw [this]

theorem verticalLevelIdeal_eq_self_of_not_exists (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (kI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) {S : Subalgebra kk L.formField}
    (h : ¬ ∃ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ S = L.comapSubalgebra R) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal L V kI S = (S : Set L.formField) := by
  classical
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal, dif_neg h]

theorem formUniformizer_mem_nonUnits_of_isVertical (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := by
  refine ⟨?_, ?_⟩
  · show L.incl L.formUniformizer ∈ R
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ L.lt.le
  · rintro ⟨-, -, hinv⟩
    have hinv' : (algebraMap g.Eb K L.ϖ)⁻¹ ∈ R := by
      have : L.incl (L.formUniformizer)⁻¹ ∈ R := hinv
      rwa [map_inv₀, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer] at this
    obtain ⟨N, e, he, hN⟩ := L.exists_uniformizer_pow_eq_mul
    apply hv.2
    refine ⟨hv.1, (map_ne_zero _).2 g.π_ne, ?_⟩
    have h1 : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K e * ((algebraMap g.Eb K L.ϖ)⁻¹) ^ N := by
      have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
      have h2 : algebraMap g.Eb K L.ϖ ^ N = algebraMap g.Eb K g.π * algebraMap g.Eb K e := by
        rw [← map_pow, hN, map_mul]
      rw [inv_pow, h2]
      have he0 : algebraMap g.Eb K e ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h2; exact pow_ne_zero N hϖ h2
      field_simp
    rw [h1]
    exact R.mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R e he) (R.pow_mem hinv' N)

theorem isUnitIn_formUniformizer_of_not_isVertical (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) L.formUniformizer := by
  have hπR : algebraMap g.Eb K g.π ∈ R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ g.π_lt.le
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
    by_contra h; exact hv ⟨hπR, h⟩
  obtain ⟨y, hy, hπ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_uniformizer_eq_mul L.toDiscretelyValuedSubfield
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_isUnitIn_embedding
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer]
  have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ L.lt.le, hϖ, ?_⟩
  have : (algebraMap g.Eb K L.ϖ)⁻¹ = algebraMap g.Eb K y * (algebraMap g.Eb K g.π)⁻¹ := by
    rw [show g.π = L.ϖ * y from hπ, map_mul]
    have hy0 : algebraMap g.Eb K y ≠ 0 := by
      intro h0; apply hU.2.1; rw [show g.π = L.ϖ * y from hπ, map_mul, h0, mul_zero]
    field_simp
  rw [this]; exact R.mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R y hy) hU.2.2
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk]

theorem exists_logCoordinates_monomialWeightIdeal_eq_spanIn (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hCC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCellChart.{u}) (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} (hF : ∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) (hV : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i))
    (hG : ∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R)
    {L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g} {L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ} {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)}
    {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g} {L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {k : ℕ}
    (hL2 : ∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (hRam : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L) (hk : ∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k)
    (i : Fin h) (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut (L i) (V i)) {R : Subalgebra g.vE.integer (K i)} (hRV : R ∈ V i) (hRv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) :
    ∃ (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i) R)) (he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl)
      (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin (r (cellAt i R)) → ℤ) →+ ℤ)),
      E (Pi.single (Fin.last C.r) 1) = ℓ (cellAt i R) ∧
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R = (L i).spanImage R (Desingularization.LogRegularModels.spanIn ((L i).comapSubalgebra R)
        {f | ∃ a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, f = ((∏ j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he j ^ a j : (L i).formFieldˣ) : (L i).formField)}) ∧
      (L i).comapSet (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R) = Desingularization.LogRegularModels.spanIn ((L i).comapSubalgebra R)
        {f | ∃ a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, f = ((∏ j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he j ^ a j : (L i).formFieldˣ) : (L i).formField)} := by
  classical
  have hP := s.lev R hRV hRv
  obtain ⟨C, he₂, hy₂, hW₂, ht₂⟩ := (hS.2.1 i).2 R hRV hRv
  obtain ⟨τ₂, hτ₂⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_eq_uniformizer_zpow (L₂ i).toDiscretelyValuedSubfield C.t ht₂
  have he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl := fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le (hRam.1 i) (he₂ a)
  have hy : ∀ a, C.y a ∈ Set.range (L i).incl := fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le (hRam.1 i) (hy₂ a)
  have hW : ∀ a, C.W a ∈ Set.range (L i).incl := fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le (hRam.1 i) (hW₂ a)
  choose ys hys using hy
  choose Ws hWs using hW
  have hϖ : (L i).ϖ ^ c = (L₂ i).ϖ := by
    have := hRam.2.2.1; rw [← hRam.2.1 i, ← hL2 i] at this; exact this
  have hτ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L i).ϖ ^ ((c : ℤ) * τ₂ s a) := fun s a => by
    rw [hτ₂ s a]
    show g.vE (L₂ i).ϖ ^ τ₂ s a = _
    rw [← hϖ, map_pow, ← zpow_natCast, ← zpow_mul]
  let C' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLogCoord p (L i) R (hF i) hRv hP C he ys hys Ws hWs _ hτ
  obtain ⟨E, hcc⟩ := hCC p kk g h K V hF hV hG L₂ n r Vc ℓ le gm cellAt idx ev hS i R hRV hRv C he₂ τ₂ hy₂ hW₂ hτ₂
  have hT := hO.2.1 (cellAt i R)
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ((L i).comapSubalgebra R) := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem s.var (s.sub R hRV)
  have hI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isTriangulationIdeal_monomialWeightIdeal g (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i)
  have hC' := fun f₀ hf₀ => Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.monomialDivisorUnitTimesMonomial kk p (L i).formField (L i).uniformizerIdeal ((L i).comapSubalgebra R) hpt C' f₀ hf₀
  have hev := fun m hm m' hm' => ((hS.2.2.2.2.2.1 i R hRV hRv).1 m hm m' hm').2
  refine ⟨C, he, E, hcc.1, ?_, ?_⟩
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_spanImage_spanIn_idealExponents (L₂ i) (L i) c hϖ R hRv hP C he₂ he τ₂ hτ₂ hτ hC'
      (Vc (cellAt i R)) (ℓ (cellAt i R)) (T (cellAt i R)) (ω (cellAt i R)) k (ev i (cellAt i R)) E hcc hT (hk (cellAt i R))
      hev _ ((hI R hRV).2 hRv)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSet_eq_spanIn_idealExponents (Desingularization.SemistableReduction.LevelSubrings.faithfullyFlatOverForm_of_linearDisjointSymm Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm) (L₂ i) (L i) c hϖ R hRv hP C he₂ he τ₂ hτ₂ hτ hC'
      (Vc (cellAt i R)) (ℓ (cellAt i R)) (T (cellAt i R)) (ω (cellAt i R)) k (ev i (cellAt i R)) E hcc hT (hk (cellAt i R))
      hev _ ((hI R hRV).2 hRv)
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem powMonomialClass_single_last {r₀ r : ℕ} (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (c : ℕ) :
    Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powMonomialClass E c (Pi.single (Fin.last r₀) 1) = E (Pi.single (Fin.last r₀) 1) := by
  show E (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c _) = _
  congr 1
  funext j
  by_cases hj : j = Fin.last r₀
  · subst hj; simp [Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent]
  · simp [Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent, hj, Pi.single_apply]

theorem exists_nsmul_single_last_mem_idealExponents {r₀ r : ℕ} (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) {Vc : Finset (Fin r → ℤ)}
    {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ} {T : Finset (Finset (Fin r → ℤ))} (hℓ : E (Pi.single (Fin.last r₀) 1) = ℓ)
    (hT : Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsUnimodularTriangulation Vc ℓ c T) (ω : (Fin r → ℤ) → ℤ) (k : ℕ) :
    ∃ N : ℕ, N • (Pi.single (Fin.last r₀) (1 : ℤ) : Fin (r₀ + 1) → ℤ) ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c T ω k := by
  classical
  refine ⟨(T.biUnion id).sup fun w => (ω w + k).toNat, fun t ht w hw => ?_⟩
  have hN : (ω w + k).toNat ≤ (T.biUnion id).sup fun w => (ω w + k).toNat :=
    Finset.le_sup (f := fun w => (ω w + k).toNat) (Finset.mem_biUnion.2 ⟨t, ht, hw⟩)
  set N := (T.biUnion id).sup fun w => (ω w + k).toNat
  rw [map_nsmul, AddMonoidHom.nsmul_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powMonomialClass_single_last, hℓ, ((hT.2.1 t ht).2.1 w hw), nsmul_eq_mul]
  have h1 : ω w + k ≤ (N : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast hN)
  have hc : (0 : ℤ) ≤ c := Int.natCast_nonneg c
  push_cast
  nlinarith

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem spanImage_comapSubalgebra_self (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.spanImage R (L.comapSubalgebra R : Set L.formField) = (R : Set K) := by
  apply Set.Subset.antisymm
  · intro x hx
    unfold Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.spanImage Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact hy
    | zero => exact R.zero_mem
    | add x y _ _ hx hy => exact R.add_mem hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hx
  · intro x hx
    unfold Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.spanImage Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    have h1 : (1 : K) ∈ L.incl '' (L.comapSubalgebra R : Set L.formField) := ⟨1, (L.comapSubalgebra R).one_mem, map_one _⟩
    have : x = (⟨x, hx⟩ : R) • (1 : K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

theorem monomialWeightIdeal_eq_spanImage_verticalLevelIdeal (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hCC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCellChart.{u}) (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} (hF : ∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) (hV : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i))
    (hG : ∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R)
    {L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g} {L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ} {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)}
    {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g} {L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {k : ℕ}
    (hL2 : ∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (hRam : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L) (hk : ∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k)
    (i : Fin h) (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut (L i) (V i)) :
    ∀ R ∈ V i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R =
      (L i).spanImage R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal (L i) (V i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i)) ((L i).comapSubalgebra R)) := by
  intro R hRV
  by_cases hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal_comapSubalgebra_of_isVertical (L i) _ s.lev hRV hv]
    obtain ⟨C, he, E, -, h1, h2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_logCoordinates_monomialWeightIdeal_eq_spanIn p hCC g hF hV hG hL2 hS hO hRam hk i s hRV hv
    rw [h2, ← h1]
  · have hne : ¬ ∃ R' ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' ∧ (L i).comapSubalgebra R = (L i).comapSubalgebra R' := by
      rintro ⟨R', -, hv', he⟩
      exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits_of_isVertical (L i) hv').2 (he ▸ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_formUniformizer_of_not_isVertical (L i) hv)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal_eq_self_of_not_exists (L i) _ hne, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanImage_comapSubalgebra_self]
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal, if_neg hv]
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk]

theorem spanIn_spanIn {k K : Type u} [Field k] [Field K] [Algebra k K] (S : Subalgebra k K) (X : Set K) :
    Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn S X) = Desingularization.LogRegularModels.spanIn S X := by
  unfold Desingularization.LogRegularModels.spanIn; rw [Submodule.span_eq]

theorem mem_spanIn_coe_of_mem {k K : Type u} [Field k] [Field K] [Algebra k K] (S : Subalgebra k K) {x : K} (hx : x ∈ S) :
    x ∈ Desingularization.LogRegularModels.spanIn S (S : Set K) :=
  Submodule.subset_span hx

theorem isCosupportedIn_verticalLevelIdeal (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hCC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCellChart.{u}) (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} (hF : ∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) (hV : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i))
    (hG : ∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R)
    {L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g} {L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ} {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)}
    {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g} {L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {k : ℕ}
    (hL2 : ∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (hRam : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L) (hk : ∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k)
    (i : Fin h) (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut (L i) (V i)) :
    Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal (L i) (V i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i))) (L i).uniformizerIdeal := by
  classical
  intro S hSX x hx
  have hpS : (L i).formUniformizer ∈ S := s.pin S hSX
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hxS : a • (L i).formUniformizer ∈ S := by rw [Subalgebra.smul_def, smul_eq_mul]; exact S.mul_mem a.2 hpS
  by_cases hv : ∃ R ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ S = (L i).comapSubalgebra R
  · obtain ⟨R, hRV, hRv, rfl⟩ := hv
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal_comapSubalgebra_of_isVertical (L i) _ s.lev hRV hRv]
    obtain ⟨C, he, E, hℓ, -, h2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_logCoordinates_monomialWeightIdeal_eq_spanIn p hCC g hF hV hG hL2 hS hO hRam hk i s hRV hRv
    rw [h2]
    obtain ⟨N, hN⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_nsmul_single_last_mem_idealExponents E hℓ (hO.2.1 (cellAt i R)) (ω (cellAt i R)) k
    refine ⟨hxS, N, ?_⟩
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_spanIn, smul_pow]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hN, ?_⟩)
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_single_last (L i) C.e he N).symm
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal_eq_self_of_not_exists (L i) _ hv]
    exact ⟨hxS, 1, by rw [pow_one]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spanIn_coe_of_mem S hxS⟩
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
