import Desingularization.LogResolution.PushedValuations.TorusStableChart
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.GaussTupleAppend
import Desingularization.LogResolution.StableChartRefinement.HenselizationOverMap
import Desingularization.LogResolution.StableChartRefinement.IsometricAutomorphismOfVariables
import Desingularization.LogResolution.StableChartRefinement.ChartTransportAlongEq
import Desingularization.LogResolution.StableChartRefinement.CastField
import Desingularization.LogResolution.StableChartRefinement.DynamicsExistence
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
namespace TorusFamily
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem isGaussTuple_of_isGaussTuple_append {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) {N M : ℕ} {a : Fin N → Ω} {c : Fin M → Ω}
    (h : IsGaussTuple (normValuation Ω) Q (Fin.append a c) 1) : IsGaussTuple (normValuation Ω) Q a 1 := by
  refine ⟨fun i => by simpa using h.1 (Fin.castAdd M i), fun p d => ?_⟩
  have hp := h.2 (MvPolynomial.rename (Fin.castAdd M) p) (Finsupp.mapDomain (Fin.castAdd M) d)
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective N M),
    MvPolynomial.eval₂_rename] at hp
  simpa [Function.comp_def] using hp

theorem adjoinTuple_le_adjoinTuple_adjoinTuple (L : IntermediateField k Ω) {m N : ℕ} (bv : Fin m → Ω) (a : Fin N → Ω) :
    adjoinTuple L a ≤ adjoinTuple (adjoinTuple L bv) a :=
  ChartCast.adjoinTuple_mono (le_sup_left : L ≤ adjoinTuple L bv) a

theorem mapsTo_adjoinTuple_of_isTorusAction {L : IntermediateField k Ω} {m N : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω} {K' : IntermediateField k Ω}
    (hGa : IsGaussTuple (normValuation Ω) K'.val a 1) {g : Ω ≃ₐ[k] Ω} (hg : IsTorusAction (L : Set Ω) (Set.range bv) a g) :
    ∀ f ∈ adjoinTuple (adjoinTuple L bv) a, g f ∈ adjoinTuple (adjoinTuple L bv) a ∧ g.symm f ∈ adjoinTuple (adjoinTuple L bv) a := by
  have hLE : L ≤ adjoinTuple (adjoinTuple L bv) a := le_trans le_sup_left le_sup_left
  have hbv : ∀ i, bv i ∈ adjoinTuple (adjoinTuple L bv) a :=
    fun i => ChartCast.mem_adjoinTuple_of_mem _ a (ChartCast.apply_mem_adjoinTuple L bv i)
  have ha : ∀ i, a i ∈ adjoinTuple (adjoinTuple L bv) a := fun i => ChartCast.apply_mem_adjoinTuple _ a i
  have hfixLa : ∀ f ∈ adjoinTuple L a, g f = f := StabilizingChartTheoremCorankSucc.apply_eq_self_of_mem_adjoinTuple g hg.2.2.1 hg.2.1
  let M := adjoinTuple (adjoinTuple L bv) a
  let E : IntermediateField k Ω :=
    { carrier := {x | g x ∈ M ∧ g.symm x ∈ M}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_mul, map_mul]
        exact ⟨mul_mem hx.1 hy.1, mul_mem hx.2 hy.2⟩
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_add, map_add]
        exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
      algebraMap_mem' := fun c => by
        simp only [Set.mem_setOf_eq, AlgEquiv.commutes]
        exact ⟨M.algebraMap_mem c, M.algebraMap_mem c⟩
      inv_mem' := fun x hx => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_inv₀, map_inv₀]
        exact ⟨inv_mem hx.1, inv_mem hx.2⟩ }
  have hM : M ≤ E := by
    refine sup_le (sup_le (fun f hf => ⟨?_, ?_⟩) ((adjoin_le_iff).2 ?_)) ((adjoin_le_iff).2 ?_)
    · rw [hg.2.2.1 f hf]; exact hLE hf
    · rw [GaussTupleAppend.symm_apply_eq_self_of_apply_eq_self (hg.2.2.1 f hf)]; exact hLE hf
    · rintro _ ⟨i, rfl⟩
      obtain ⟨w, hw, hw1, hgw⟩ := StableToricRefinement.AutomorphismAction.NormOneMultiplier.exists_norm_one_multiplier hGa hg ⟨i, rfl⟩
      have hwM : w ∈ M := adjoinTuple_le_adjoinTuple_adjoinTuple L bv a hw
      have hw0 : w ≠ 0 := by
        intro h
        rw [h, norm_zero] at hw1
        exact zero_ne_one hw1
      refine ⟨?_, ?_⟩
      · show g (bv i) ∈ M
        rw [hgw]; exact mul_mem (hbv i) hwM
      · show g.symm (bv i) ∈ M
        have hs : g.symm (bv i) = bv i * w⁻¹ := by
          rw [AlgEquiv.symm_apply_eq, map_mul, map_inv₀, hfixLa w hw, hgw, mul_assoc,
            mul_inv_cancel₀ hw0, mul_one]
        rw [hs]; exact mul_mem (hbv i) (inv_mem hwM)
    · rintro _ ⟨i, rfl⟩
      refine ⟨?_, ?_⟩
      · show g (a i) ∈ M
        rw [hg.2.1 i]; exact ha i
      · show g.symm (a i) ∈ M
        rw [GaussTupleAppend.symm_apply_eq_self_of_apply_eq_self (hg.2.1 i)]; exact ha i
  exact fun f hf => hM hf

theorem mem_henselizationOver_of_isTorusAction {L : IntermediateField k Ω} {m N : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω} {K' : IntermediateField k Ω}
    (hGa : IsGaussTuple (normValuation Ω) K'.val a 1) {g : Ω ≃ₐ[k] Ω} (hg : IsTorusAction (L : Set Ω) (Set.range bv) a g) :
    ∀ f ∈ adjoinTuple L bv, g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple (adjoinTuple L bv) a) ∧ g.symm f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple (adjoinTuple L bv) a) := by
  intro f hf
  have h := mapsTo_adjoinTuple_of_isTorusAction hGa hg f ((le_sup_left : adjoinTuple L bv ≤ adjoinTuple (adjoinTuple L bv) a) hf)
  exact ⟨GaussTupleAppend.mem_henselizationOver_of_mem h.1, GaussTupleAppend.mem_henselizationOver_of_mem h.2⟩

theorem exists_norm_sub_le_lt_one_of_isTorusAction {L : IntermediateField k Ω} {z : Set Ω} {N : ℕ} {a : Fin N → Ω} {g : Ω ≃ₐ[k] Ω}
    (hg : IsTorusAction (L : Set Ω) z a g) (hκ : ∀ c ∈ κg, c ∈ L) : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ κg, ‖g c - c‖ ≤ ρ :=
  ⟨0, zero_lt_one, fun c hc => by rw [hg.2.2.1 c (hκ c hc), sub_self, norm_zero]⟩

theorem image_henselizationOver_eq_of_isTorusAction {L : IntermediateField k Ω} {m N : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω}
    {K' : IntermediateField k Ω} (hGa : IsGaussTuple (normValuation Ω) K'.val a 1) {g : Ω ≃ₐ[k] Ω}
    (hg : IsTorusAction (L : Set Ω) (Set.range bv) a g) (hκ : ∀ c ∈ κg, c ∈ L) :
    g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple (adjoinTuple L bv) a) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple (adjoinTuple L bv) a) :=
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.algEquiv_image_eq_of_isometry g hg.1 (fun c hc _ => hg.2.2.1 c (hκ c hc))
    (fun f hf => (mapsTo_adjoinTuple_of_isTorusAction hGa hg f hf).1) (fun f hf => (mapsTo_adjoinTuple_of_isTorusAction hGa hg f hf).2)

noncomputable def torusFamily {L : IntermediateField k Ω} {m N : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω}
    {K' : IntermediateField k Ω} (hGa : IsGaussTuple (normValuation Ω) K'.val a 1) (g : Ω ≃ₐ[k] Ω)
    (hg : IsTorusAction (L : Set Ω) (Set.range bv) a g) (hκ : ∀ c ∈ κg, c ∈ L) : AutomorphismFamily κg (adjoinTuple L bv) a where
  g := g
  iso := hg.1
  apply_param_eq := hg.2.1
  hens_eq := image_henselizationOver_eq_of_isTorusAction hGa hg hκ
  linked := exists_norm_sub_le_lt_one_of_isTorusAction hg hκ

end TorusFamily
end Desingularization.LogResolution.PushedBall.PushedRefinement
