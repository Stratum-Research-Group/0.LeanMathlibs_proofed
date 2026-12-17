import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableShiftParams
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F]

theorem isGaussTuple_mul {L : IntermediateField k F} {N : ℕ} {b : Fin N → F} {ρ : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation F) L.val b ρ) (v : Fin N → L) :
    IsGaussTuple (normValuation F) L.val (fun i => b i * v i) (fun i => ρ i * ‖(v i : F)‖₊) := by
  classical
  have hb := (norm_le_norm_eval₂_of_isGaussTuple hG).1
  refine isGaussTuple_of_norm_le (fun i => by rw [norm_mul, hb]; simp) fun p d => ?_
  let q : MvPolynomial (Fin N) L := ∑ e ∈ p.support, monomial e (p.coeff e * ∏ i, v i ^ e i)
  have hq : eval₂ (L.val : L →+* F) b q = eval₂ (L.val : L →+* F) (fun i => b i * v i) p := by
    rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.eval₂_eq_sum_support L.val (fun i => b i * v i) p]
    simp only [q, eval₂_sum, eval₂_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [RingHom.coe_coe, map_mul, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]
    simp only [IntermediateField.coe_val]
    ring
  have hqd : q.coeff d = p.coeff d * ∏ i, v i ^ d i := by
    simp only [q, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq' p.support d]
    split_ifs with hd
    · rfl
    · rw [notMem_support_iff.1 hd, zero_mul]
  have hG' := (norm_le_norm_eval₂_of_isGaussTuple hG).2 q d
  rw [hqd, hq] at hG'
  refine le_trans (le_of_eq ?_) hG'
  change ‖((p.coeff d : L) : F)‖ * _ = ‖(((p.coeff d * ∏ i, v i ^ d i : L)) : F)‖ * _
  simp only [IntermediateField.coe_mul, IntermediateField.coe_prod, IntermediateField.coe_pow,
    norm_mul, norm_prod, norm_pow, mul_pow, Finset.prod_mul_distrib]
  ring
end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem embedding_mem_of_mem_base_of_isClosed (hT : HenselianIsRestrictedPowerSeries.{u}) (Y : PushedEmbedding X) (E : Subfield Ω) (hE : IsClosed (E : Set Ω)) (hKE : ∀ f ∈ K, f ∈ E)
    (hsE : ∀ i, Y.s' i / Y.u ∈ E) (f : adjoinParams K ![Y.u]) (hf : (f : Ω) ∈ K) : Y.Q f ∈ E := by
  obtain ⟨B, hB, hR⟩ := X.C₃.aff
  obtain ⟨g, hg, h, hh, hfgh⟩ := (hB.2.2 f).1 hf
  have hBR : ∀ z ∈ B, z ∈ X.C₃.R := fun z hz => by
    rw [← SetLike.mem_coe, hR]; exact ⟨z, hz, 1, B.one_mem, by simp, by simp⟩
  have hBK : ∀ z ∈ B, z ∈ K := fun z hz => (hB.2.2 z).2 ⟨z, hz, 1, B.one_mem, by simp⟩
  have key : ∀ z (hz : z ∈ B), Y.Q ⟨z, (le_sup_left : K ≤ adjoinParams K ![Y.u]) (hBK z hz)⟩ ∈ E := by
    intro z hz
    exact embedding_mem_of_mem_thirdChart_of_isClosed hT Y E hE hKE hsE ⟨⟨z, hBK z hz⟩, hBR z hz⟩ _ rfl
  have e : f = (⟨g, (le_sup_left : K ≤ adjoinParams K ![Y.u]) (hBK g hg)⟩ : adjoinParams K ![Y.u]) /
      ⟨h, (le_sup_left : K ≤ adjoinParams K ![Y.u]) (hBK h hh)⟩ := Subtype.ext hfgh
  rw [e, map_div₀]
  exact E.div_mem (key g hg) (key h hh)

noncomputable abbrev baseFieldImage (Y : PushedEmbedding X) : IntermediateField k Ω :=
  (Y.Q.comp (IntermediateField.inclusion (le_sup_left : K ≤ adjoinParams K ![Y.u]))).fieldRange

theorem isGaussTuple_gaussVariable (hT : HenselianIsRestrictedPowerSeries.{u}) (Y : PushedEmbedding X) :
    IsGaussTuple (normValuation Ω) (adjoinParams (baseFieldImage Y) (Fin.append a Y.c)).val ![Y.u] ![Y.ru] := by
  have h3 : IsGaussTuple (normValuation Ω) (adjoinParams K a).val (Fin.append (Fin.append ![Y.u] Y.s') Y.c)
      (Fin.append (Fin.append ![Y.ru] 1) 1) := by
    have := isGaussTuple_comp_of_injective Y.gauss (Fin.cast_injective (Nat.add_assoc 1 X.e X.e))
    rw [Fin.append_assoc, Fin.append_assoc, append_one_one]
    exact this
  have h4 := isGaussTuple_sup_adjoin_of_append h3
  have h5 : IsGaussTuple (normValuation Ω) (adjoinParams K a).val (Fin.append ![Y.u] Y.s') (Fin.append ![Y.ru] 1) := by
    have := isGaussTuple_comp_of_injective h3 (Fin.castAdd_injective _ X.e)
    convert this using 1 <;> funext i <;> simp [Fin.append_left]
  have h6 := isGaussTuple_swap h5 h4
  have hA : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) Y.c).val ![Y.u] ![Y.ru] := by
    have := isGaussTuple_comp_of_injective h6 (Fin.castAdd_injective 1 X.e)
    convert this using 1 <;> funext i <;> simp [Fin.append_left]
  have hB := isGaussTuple_sup_adjoin_of_append h6
  have huL : Y.u ∈ adjoinParams (adjoinParams (adjoinParams K a) Y.c) ![Y.u] := mem_sup_adjoin_range_self (adjoinParams (adjoinParams K a) Y.c) ![Y.u] 0
  have hC := isGaussTuple_mul hB (fun _ => (⟨Y.u, huL⟩ : adjoinParams (adjoinParams (adjoinParams K a) Y.c) ![Y.u])⁻¹)
  have hD := isGaussTuple_swap hA hC
  set M := adjoinParams (adjoinParams K a) Y.c ⊔ adjoin k (range fun i => Y.s' i *
    (((⟨Y.u, huL⟩ : adjoinParams (adjoinParams (adjoinParams K a) Y.c) ![Y.u])⁻¹ : adjoinParams (adjoinParams (adjoinParams K a) Y.c) ![Y.u]) : Ω)) with hMdef
  let E := M.toSubfield.topologicalClosure
  have hME : ∀ z ∈ M, z ∈ E := fun z hz => Subfield.le_topologicalClosure _ hz
  have hKM : K ≤ M := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have haM : ∀ i, a i ∈ M := fun i => (le_sup_left.trans le_sup_left : adjoinParams K a ≤ M) (mem_sup_adjoin_range_self K a i)
  have hcM : ∀ i, Y.c i ∈ M := fun i => (le_sup_left : adjoinParams (adjoinParams K a) Y.c ≤ M) (mem_sup_adjoin_range_self (adjoinParams K a) Y.c i)
  have hsM : ∀ i, Y.s' i / Y.u ∈ M := fun i => by
    have := (le_sup_right : adjoin k _ ≤ M) (subset_adjoin k _ ⟨i, rfl⟩)
    convert this using 1
    simp [div_eq_mul_inv]
  have hQ : ∀ z ∈ baseFieldImage Y, z ∈ E := by
    intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    exact embedding_mem_of_mem_base_of_isClosed hT Y E (Subfield.isClosed_topologicalClosure _) (fun f hf => hME _ (hKM hf))
      (fun i => hME _ (hsM i)) _ f.2
  let E' : IntermediateField k Ω := { E with algebraMap_mem' := fun x => hME _ (M.algebraMap_mem x) }
  have hle : adjoinParams (baseFieldImage Y) (Fin.append a Y.c) ≤ E' := by
    refine sup_le (fun z hz => hQ z hz) ((adjoin_le_iff).2 ?_)
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact hME _ (haM i)
    · simp only [Fin.append_right]; exact hME _ (hcM i)
  refine isGaussTuple_of_dense hD fun z hz ε hε => ?_
  obtain ⟨c, hc, hd⟩ := Metric.mem_closure_iff.1 (show z ∈ E from hle hz) ε hε
  exact ⟨c, hc, by rwa [dist_eq_norm] at hd⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
