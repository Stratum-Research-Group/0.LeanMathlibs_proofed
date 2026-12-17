import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

namespace TorusActions
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j)

noncomputable abbrev sumPieces : (Π₀ l, G.pc l) →ₗ[k] K := DFinsupp.lsum ℕ fun l => (G.pc l).subtype

lemma sumPieces_injective : Function.Injective (sumPieces G) := G.indep.dfinsupp_lsum_injective

noncomputable def sumEquivRange : (Π₀ l, G.pc l) ≃ₗ[k] LinearMap.range (sumPieces G) :=
  LinearEquiv.ofInjective _ (sumPieces_injective G)

noncomputable def scaledSum (χ : (Fin j → ℤ) → k) : (Π₀ l, G.pc l) →ₗ[k] K :=
  DFinsupp.lsum ℕ fun l => χ l • (G.pc l).subtype

noncomputable def scaleOnRange (χ : (Fin j → ℤ) → k) : LinearMap.range (sumPieces G) →ₗ[k] K :=
  scaledSum G χ ∘ₗ (sumEquivRange G).symm.toLinearMap

lemma mem_range_sumPieces_of_mem_component {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) : x ∈ LinearMap.range (sumPieces G) :=
  ⟨DFinsupp.single l ⟨x, hx⟩, by simp [sumPieces]⟩

lemma range_sumPieces : LinearMap.range (sumPieces G) = ⨆ l, G.pc l :=
  (Submodule.iSup_eq_range_dfinsupp_lsum _).symm

lemma scaleOnRange_of_mem_component (χ : (Fin j → ℤ) → k) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) :
    scaleOnRange G χ ⟨x, mem_range_sumPieces_of_mem_component G hx⟩ = χ l • x := by
  have : (sumEquivRange G).symm ⟨x, mem_range_sumPieces_of_mem_component G hx⟩ = DFinsupp.single l ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]; ext; simp [sumEquivRange, sumPieces]
  simp [scaleOnRange, this, scaledSum]

open Classical in
noncomputable def scaleFun (χ : (Fin j → ℤ) → k) (x : K) : K :=
  if h : x ∈ LinearMap.range (sumPieces G) then scaleOnRange G χ ⟨x, h⟩ else 0

lemma scaleFun_of_mem_component (χ : (Fin j → ℤ) → k) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) :
    scaleFun G χ x = algebraMap k K (χ l) * x := by
  rw [scaleFun, dif_pos (mem_range_sumPieces_of_mem_component G hx), scaleOnRange_of_mem_component G χ hx, Algebra.smul_def]

lemma scaleFun_add (χ : (Fin j → ℤ) → k) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    scaleFun G χ (x + y) = scaleFun G χ x + scaleFun G χ y := by
  rw [← range_sumPieces] at hx hy
  have hxy := add_mem hx hy
  rw [scaleFun, scaleFun, scaleFun, dif_pos hx, dif_pos hy, dif_pos hxy, ← map_add]; rfl

lemma scaleFun_smul (χ : (Fin j → ℤ) → k) (c : k) {x : K} (hx : x ∈ ⨆ l, G.pc l) :
    scaleFun G χ (c • x) = c • scaleFun G χ x := by
  rw [← range_sumPieces] at hx
  have hcx := Submodule.smul_mem _ c hx
  rw [scaleFun, scaleFun, dif_pos hx, dif_pos hcx, ← map_smul]; rfl

lemma scaleFun_zero (χ : (Fin j → ℤ) → k) : scaleFun G χ 0 = 0 := by
  simpa using scaleFun_of_mem_component G χ (l := 0) (Submodule.zero_mem _)

lemma scaleFun_mem_iSup_component (χ : (Fin j → ℤ) → k) {x : K} (hx : x ∈ ⨆ l, G.pc l) : scaleFun G χ x ∈ ⨆ l, G.pc l := by
  induction hx using Submodule.iSup_induction' with
  | mem l x h =>
    rw [scaleFun_of_mem_component G χ h, ← Algebra.smul_def]
    exact Submodule.mem_iSup_of_mem l (Submodule.smul_mem _ _ h)
  | zero => rw [scaleFun_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => rw [scaleFun_add G χ hx hy]; exact add_mem ihx ihy

lemma mul_mem_iSup_component {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) : x * y ∈ ⨆ l, G.pc l := by
  induction hx using Submodule.iSup_induction' with
  | mem l x h =>
    induction hy using Submodule.iSup_induction' with
    | mem l' y h' => exact Submodule.mem_iSup_of_mem _ (G.mul l l' x y h h')
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y y' _ _ ihy ihy' => rw [mul_add]; exact add_mem ihy ihy'
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x x' _ _ ihx ihx' => rw [add_mul]; exact add_mem ihx ihx'

variable {G} in
lemma scaleFun_mul (χ : (Fin j → ℤ) → k) (hχ : ∀ l l', χ (l + l') = χ l * χ l') {x y : K}
    (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) : scaleFun G χ (x * y) = scaleFun G χ x * scaleFun G χ y := by
  induction hx using Submodule.iSup_induction' with
  | mem l x h =>
    induction hy using Submodule.iSup_induction' with
    | mem l' y h' =>
      rw [scaleFun_of_mem_component G χ (G.mul l l' x y h h'), scaleFun_of_mem_component G χ h, scaleFun_of_mem_component G χ h', hχ, map_mul]; ring
    | zero => rw [mul_zero, scaleFun_zero, mul_zero]
    | add y y' hy hy' ihy ihy' =>
      have hx : x ∈ ⨆ l, G.pc l := Submodule.mem_iSup_of_mem l h
      rw [mul_add, scaleFun_add G χ (mul_mem_iSup_component G hx hy) (mul_mem_iSup_component G hx hy'), ihy, ihy', scaleFun_add G χ hy hy', mul_add]
  | zero => rw [zero_mul, scaleFun_zero, zero_mul]
  | add x x' hx hx' ihx ihx' =>
    rw [add_mul, scaleFun_add G χ (mul_mem_iSup_component G hx hy) (mul_mem_iSup_component G hx' hy), ihx, ihx', scaleFun_add G χ hx hx', add_mul]

lemma scaleFun_scaleFun_of_mul_eq_one (χ χ' : (Fin j → ℤ) → k) (h : ∀ l, χ' l * χ l = 1) {x : K} (hx : x ∈ ⨆ l, G.pc l) :
    scaleFun G χ' (scaleFun G χ x) = x := by
  induction hx using Submodule.iSup_induction' with
  | mem l x hx =>
    have h1 : scaleFun G χ x ∈ G.pc l := by
      rw [scaleFun_of_mem_component G χ hx, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hx
    rw [scaleFun_of_mem_component G χ' h1, scaleFun_of_mem_component G χ hx, ← mul_assoc, ← map_mul, h, map_one, one_mul]
  | zero => rw [scaleFun_zero, scaleFun_zero]
  | add x y hx hy ihx ihy => rw [scaleFun_add G χ hx hy, scaleFun_add G χ' (scaleFun_mem_iSup_component G χ hx) (scaleFun_mem_iSup_component G χ hy), ihx, ihy]

lemma one_mem_iSup_component : (1 : K) ∈ ⨆ l, G.pc l := Submodule.mem_iSup_of_mem 0 G.one

def gradedSpan : Subalgebra k K := (⨆ l, G.pc l).toSubalgebra (one_mem_iSup_component G) (fun _ _ => mul_mem_iSup_component G)

lemma scaleFun_algebraMap (χ : (Fin j → ℤ) → k) (h0 : χ 0 = 1) (c : k) : scaleFun G χ (algebraMap k K c) = algebraMap k K c := by
  rw [Algebra.algebraMap_eq_smul_one, scaleFun_smul G χ c (one_mem_iSup_component G), scaleFun_of_mem_component G χ G.one, h0, map_one, one_mul]

noncomputable def scalingAlgHom (χ : (Fin j → ℤ) → k) (h0 : χ 0 = 1) (hχ : ∀ l l', χ (l + l') = χ l * χ l') :
    gradedSpan G →ₐ[k] gradedSpan G where
  toFun x := ⟨scaleFun G χ x, scaleFun_mem_iSup_component G χ x.2⟩
  map_one' := Subtype.ext (by simpa using scaleFun_algebraMap G χ h0 1)
  map_mul' x y := Subtype.ext (scaleFun_mul χ hχ x.2 y.2)
  map_zero' := Subtype.ext (scaleFun_zero G χ)
  map_add' x y := Subtype.ext (scaleFun_add G χ x.2 y.2)
  commutes' c := Subtype.ext (scaleFun_algebraMap G χ h0 c)

lemma scalingAlgHom_apply (χ : (Fin j → ℤ) → k) (h0 : χ 0 = 1) (hχ : ∀ l l', χ (l + l') = χ l * χ l') (x : gradedSpan G) :
    (scalingAlgHom G χ h0 hχ x : K) = scaleFun G χ x := rfl

noncomputable def scalingAlgEquiv (χ χ' : (Fin j → ℤ) → k) (h0 : χ 0 = 1) (hχ : ∀ l l', χ (l + l') = χ l * χ l')
    (h0' : χ' 0 = 1) (hχ' : ∀ l l', χ' (l + l') = χ' l * χ' l')
    (h : ∀ l, χ' l * χ l = 1) (h' : ∀ l, χ l * χ' l = 1) : gradedSpan G ≃ₐ[k] gradedSpan G :=
  AlgEquiv.ofAlgHom (scalingAlgHom G χ h0 hχ) (scalingAlgHom G χ' h0' hχ')
    (AlgHom.ext fun x => Subtype.ext (scaleFun_scaleFun_of_mul_eq_one G χ' χ h' x.2))
    (AlgHom.ext fun x => Subtype.ext (scaleFun_scaleFun_of_mul_eq_one G χ χ' h x.2))

def character (t : Fin j → kˣ) (l : Fin j → ℤ) : k := ((∏ i, t i ^ l i : kˣ) : k)

lemma character_zero (t : Fin j → kˣ) : character t 0 = 1 := by simp [character]

lemma character_add (t : Fin j → kˣ) (l l' : Fin j → ℤ) : character t (l + l') = character t l * character t l' := by
  simp [character, zpow_add, Finset.prod_mul_distrib]

lemma character_inv_mul (t : Fin j → kˣ) (l : Fin j → ℤ) : character t⁻¹ l * character t l = 1 := by
  rw [character, character, ← Units.val_mul, ← Finset.prod_mul_distrib]; simp

end TorusActions

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TorusActions in
theorem torusActsByAlgEquiv (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] : TorusActsByAlgEquiv vk := by
  intro K _ _ j G t
  have : IsFractionRing (gradedSpan G) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  let e := scalingAlgEquiv G (character t) (character t⁻¹) (character_zero t) (character_add t) (character_zero t⁻¹) (character_add t⁻¹)
    (character_inv_mul t) (fun l => by rw [mul_comm]; exact character_inv_mul t l)
  let σr : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  have key : ∀ x : gradedSpan G, σr (x : K) = scaleFun G (character t) x := fun x =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K) (L := K) e.toRingEquiv x
  refine ⟨{ σr with commutes' := fun c => ?_ }, fun l f hf => ?_⟩
  · have hc := key (algebraMap k (gradedSpan G) c)
    exact hc.trans (scaleFun_algebraMap G _ (character_zero t) c)
  · have hfB : f ∈ gradedSpan G := Submodule.mem_iSup_of_mem l hf
    have := key ⟨f, hfB⟩
    exact this.trans (scaleFun_of_mem_component G _ hf)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
