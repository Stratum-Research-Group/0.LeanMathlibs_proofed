import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleCutChart
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormConsequences
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem radical_singleton_eq_of_isUnitIn {R : Subalgebra vk.integer K} {u : K} (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R u) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {u} = (R : Set K) := by
  ext f
  refine ⟨fun h => h.1, fun hf => ⟨hf, 1, ?_⟩⟩
  rw [pow_one]
  have := Submodule.smul_mem (Submodule.span R {u}) (⟨f * u⁻¹, R.mul_mem hf hu.2.2⟩ : R) (Submodule.subset_span rfl)
  rwa [Subalgebra.smul_def, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu.2.1, mul_one] at this

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem logMonomialsLinearIndependent_of_inclusion (L : FunctionFieldForm g K) {r c d : ℕ} (e : Fin r → L.FormFieldˣ) (y : Fin c → L.FormField) (W : Fin d → L.FormField) (Q : Set (g.Eb × (Fin r → ℤ)))
    (Q' : Set (L.E × (Fin r → ℤ))) (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := g.Eb) (inclUnits L e) Q (L.incl ∘ y) (L.incl ∘ W)) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L.E) e Q' y W := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent
  refine linearIndependent_of_linearIndependent_inclusion L _ ?_
  unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent at h
  convert h using 2 with t
  rw [map_mul, inclusion_monomial, Finsupp.prod, Finsupp.prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]
  rcases i with i | i <;> rfl

theorem exists_isLogChartWith_on_form_of_isLogChart (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (A : Subalgebra g.vE.integer K) (r c d : ℕ) (e : Fin r → Kˣ)
    (Q : Set (g.Eb × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (a₀ : g.Eb × (Fin r → ℤ)) (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A e Q y W a₀) :
    ∃ (sE : Finset g.Eb) (sK : Finset K), ∀ L : FunctionFieldForm g K, LevelContains L sE sK →
      ∃ (e' : Fin r → L.FormFieldˣ) (yw : Fin c → L.FormField) (Ww : Fin d → L.FormField) (m : ℕ) (t : Fin m → Fin r → g.Ebˣ),
        inclUnits L e' = e ∧ L.incl ∘ yw = y ∧ L.incl ∘ Ww = W ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t = Q ∧ IsChartDefinedOverForm L A ∧
        IsLogChartWith L (L.restrictSubalgebra A) t e' (joinCoordinates yw Ww) ∧ L.restrictSubalgebra '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) := by
  classical
  obtain ⟨m, t, hm, rfl⟩ := h.2.1
  obtain ⟨G, hG1, hG2⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents.exists_finset_monomialTerm_generating Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated e h.2.1
  choose! fq hfq using hG1
  obtain ⟨sA, hsA⟩ := h.1.1
  refine ⟨(G.image fq).image Prod.fst,
    Finset.univ.image (fun i => (e i : K)) ∪ Finset.univ.image y ∪ Finset.univ.image W ∪ sA, fun L hL => ?_⟩
  have he : ∀ i, ∃ w : L.FormField, L.incl w = e i := fun i => hL.2 _ (by simp)
  have hy : ∀ i, ∃ w : L.FormField, L.incl w = y i := fun i => hL.2 _ (by simp)
  have hW : ∀ i, ∃ w : L.FormField, L.incl w = W i := fun i => hL.2 _ (by simp)
  have hsA' : ∀ x ∈ sA, ∃ w : L.FormField, L.incl w = x := fun x hx => hL.2 _ (by simp [hx])
  choose ew hew using he
  choose yw hyw using hy
  choose Ww hWw using hW
  have hew0 : ∀ i, ew i ≠ 0 := fun i h0 => (e i).ne_zero (by rw [← hew i, h0, map_zero])
  set e' : Fin r → L.FormFieldˣ := fun i => Units.mk0 (ew i) (hew0 i) with he'
  have hE : inclUnits L e' = e := funext fun i => Units.ext (by simp [inclUnits, he', hew])
  have hY : L.incl ∘ yw = y := funext fun i => hyw i
  have hWe : L.incl ∘ Ww = W := funext fun i => hWw i
  have h' : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A (inclUnits L e') (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) (L.incl ∘ yw) (L.incl ∘ Ww) a₀ := by
    rw [hE, hY, hWe]; exact h
  have hA : IsChartDefinedOverForm L A := by
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · have h1 : Algebra.adjoin g.vE.integer (sA : Set K) ≤ L.baseChangeSubalgebra (L.restrictSubalgebra A) := by
        refine Algebra.adjoin_le fun x hx => ?_
        obtain ⟨w, rfl⟩ := hsA' x hx
        refine Algebra.subset_adjoin ⟨w, ?_, rfl⟩
        show L.incl w ∈ A
        rw [← hsA]; exact Algebra.subset_adjoin hx
      rwa [hsA] at h1
    · rintro x ⟨w, hw, rfl⟩; exact hw
  let φ : L.E × (Fin r → ℤ) → g.Eb × (Fin r → ℤ) := fun q => (((q.1 : L.E) : g.Eb), q.2)
  have hφ : Function.Injective φ := fun a b hab => by
    simp only [φ, Prod.mk.injEq] at hab
    exact Prod.ext (Subtype.ext hab.1) hab.2
  let GLv := (G.image fq).preimage φ hφ.injOn
  have hGLv : ∀ q, q ∈ GLv ↔ φ q ∈ G.image fq := fun q => Finset.mem_preimage
  have hc1 : ∀ q ∈ GLv, (((q.1 : L.E) : g.Eb), q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t := by
    intro q hq
    obtain ⟨x, hx, hxq⟩ := Finset.mem_image.1 ((hGLv q).1 hq)
    rw [show (((q.1 : L.E) : g.Eb), q.2) = φ q from rfl, ← hxq]
    exact (hfq x hx).1
  have hc2 : ∀ T : Subalgebra g.vE.integer K, (∀ q ∈ GLv, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e') (((q.1 : L.E) : g.Eb), q.2) ∈ T) →
      ∀ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e') q ∈ T := by
    intro T hT
    rw [hE] at hT ⊢
    refine hG2 T fun x hx => ?_
    have hmem : (fq x).1 ∈ L.E := hL.1 _ (Finset.mem_image.2 ⟨fq x, Finset.mem_image_of_mem _ hx, rfl⟩)
    have hq : ((⟨(fq x).1, hmem⟩ : L.E), (fq x).2) ∈ GLv := (hGLv _).2 (Finset.mem_image_of_mem _ hx)
    have := hT _ hq
    rw [(hfq x hx).2]
    exact this
  obtain ⟨hlg, hsp⟩ := isLogChartWith_restrictSubalgebra_and_image_spec chartSpecDescends L π A t hm e' yw Ww a₀ h' hA GLv hc1 hc2
  exact ⟨e', yw, Ww, m, t, hE, hY, hWe, rfl, hA, hlg, hsp⟩

theorem monoidTermAlgebra_eq_logChartAlgebra (L : FunctionFieldForm g K) {c d m : ℕ} (t : Fin m → Fin 0 → g.Ebˣ) (yw : Fin c → L.FormField) (Ww : Fin d → L.FormField)
    (ht : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (Fin.elim0 : Fin 0 → Fin 0 → g.Ebˣ)) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := L.valuation) (fun i : Fin 0 => i.elim0 : Fin 0 → L.FormFieldˣ) Set.univ yw Ww = logChartAlgebra L t (fun i => i.elim0) (joinCoordinates yw Ww) := by
  have hmem : ∀ q : L.E × (Fin 0 → ℤ), q ∈ polytopeMonoid L.toDiscreteSubfieldOver t := fun q => by
    show (((q.1 : L.E) : g.Eb), q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
    rw [ht]; simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid, Set.mem_setOf_eq]; intro s; exact s.elim0
  have hz : Set.range (joinCoordinates yw Ww) = Set.range yw ∪ Set.range Ww := by
    rw [show joinCoordinates yw Ww = Sum.elim yw Ww ∘ finSumFinEquiv.symm from rfl, EquivLike.range_comp, Set.Sum.elim_range]
  have hterm : {f | ∃ q ∈ polytopeMonoid L.toDiscreteSubfieldOver t, f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (fun i : Fin 0 => i.elim0 : Fin 0 → L.FormFieldˣ) q} =
      {f | ∃ q ∈ (Set.univ : Set (L.E × (Fin 0 → ℤ))), f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (fun i : Fin 0 => i.elim0 : Fin 0 → L.FormFieldˣ) q} := by
    ext f
    exact ⟨fun ⟨q, _, hq⟩ => ⟨q, Set.mem_univ _, hq⟩, fun ⟨q, _, hq⟩ => ⟨q, hmem q, hq⟩⟩
  have hr0 : Set.range (Fin.elim0 : Fin 0 → L.FormField) = ∅ := Set.range_eq_empty _
  unfold logChartAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra
  congr 1
  rw [hterm, hz, hr0, Set.union_empty, Set.union_assoc]

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isLogChart_span_of_isEtaleInclusion_monoidTermAlgebra {A' P' : Subalgebra vk.integer K} (ϖ : k) (hϖ : ϖ ≠ 0) {c d : ℕ} (y : Fin c → K) (W : Fin d → K)
    (hch : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A') (heq : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (fun i : Fin 0 => i.elim0 : Fin 0 → Kˣ) Set.univ y W = P')
    (hle : P' ≤ A') (het : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion P' A' hle)
    (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := k) (fun i => i.elim0 : Fin 0 → Kˣ) Set.univ y W) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart (fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {algebraMap k K ϖ}) A' (r := 0) (fun i => i.elim0) Set.univ y W (1, 0) := by
  subst heq
  have ht : ∀ a : k, algebraMap k K a = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (fun i : Fin 0 => i.elim0 : Fin 0 → Kˣ) (a, 0) := fun a => by
    simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]
  refine ⟨hch, ⟨0, Fin.elim0, fun _ => rfl, ?_⟩, ⟨hle, het⟩, hI, Set.mem_univ _, one_ne_zero, fun _ _ _ => ⟨0, Set.mem_univ _⟩, fun R hR => ?_⟩
  · ext q; simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid]
  · have hAR : A' ≤ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR
    have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap k K ϖ) :=
      ⟨hAR (hle (Algebra.subset_adjoin (Or.inl (Or.inl ⟨(ϖ, 0), Set.mem_univ _, ht ϖ⟩)))), (map_ne_zero _).2 hϖ,
        by rw [← map_inv₀]; exact hAR (hle (Algebra.subset_adjoin (Or.inl (Or.inl ⟨(ϖ⁻¹, 0), Set.mem_univ _, ht ϖ⁻¹⟩))))⟩
    rw [radical_span, ← ht 1, map_one, radical_singleton_eq_of_isUnitIn hU, radical_singleton_eq_of_isUnitIn ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩]

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isLogChart_uniformizerIdeal_of_isLogChartWith (L : FunctionFieldForm g K) (A' : Subalgebra L.valuation.integer L.FormField) {c d m : ℕ} (t : Fin m → Fin 0 → g.Ebˣ) (e' : Fin 0 → L.FormFieldˣ)
    (yw : Fin c → L.FormField) (Ww : Fin d → L.FormField) (ht : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (Fin.elim0 : Fin 0 → Fin 0 → g.Ebˣ))
    (h : IsLogChartWith L A' t e' (joinCoordinates yw Ww)) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L.E) (fun i => i.elim0 : Fin 0 → L.FormFieldˣ) Set.univ yw Ww) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart L.uniformizerIdeal A' (r := 0) (fun i => i.elim0) Set.univ yw Ww (1, 0) := by
  obtain rfl : e' = fun i => i.elim0 := funext fun i => i.elim0
  obtain ⟨hch, -, ⟨hle, het⟩, -⟩ := h
  exact isLogChart_span_of_isEtaleInclusion_monoidTermAlgebra L.subfieldUniformizer (fun h0 => L.ne (congrArg Subtype.val h0)) yw Ww hch (monoidTermAlgebra_eq_logChartAlgebra L t yw Ww ht) hle het hI

end
end Desingularization.SemistableReduction.LevelIdeals
