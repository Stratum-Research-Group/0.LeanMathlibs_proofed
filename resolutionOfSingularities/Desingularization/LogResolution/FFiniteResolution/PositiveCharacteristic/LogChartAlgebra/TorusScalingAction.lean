import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace TorusScaling
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

noncomputable abbrev sumPieces : (Π₀ l, G.pc l) →ₗ[k] K := DFinsupp.lsum ℕ fun l => (G.pc l).subtype

lemma sumPieces_injective : Function.Injective (sumPieces G) := G.indep.dfinsupp_lsum_injective

noncomputable def dfinsuppEquivRangeSum : (Π₀ l, G.pc l) ≃ₗ[k] LinearMap.range (sumPieces G) :=
  LinearEquiv.ofInjective _ (sumPieces_injective G)

noncomputable def scaledSumPieces (χ : (Fin j → ℤ) → k) : (Π₀ l, G.pc l) →ₗ[k] K :=
  DFinsupp.lsum ℕ fun l => χ l • (G.pc l).subtype

noncomputable def scaleOnRange (χ : (Fin j → ℤ) → k) : LinearMap.range (sumPieces G) →ₗ[k] K :=
  scaledSumPieces G χ ∘ₗ (dfinsuppEquivRangeSum G).symm.toLinearMap

lemma mem_range_sumPieces_of_mem_component {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) : x ∈ LinearMap.range (sumPieces G) :=
  ⟨DFinsupp.single l ⟨x, hx⟩, by simp [sumPieces]⟩

lemma range_sumPieces : LinearMap.range (sumPieces G) = ⨆ l, G.pc l :=
  (Submodule.iSup_eq_range_dfinsupp_lsum _).symm

lemma scaleOnRange_of_mem_component (χ : (Fin j → ℤ) → k) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) :
    scaleOnRange G χ ⟨x, mem_range_sumPieces_of_mem_component G hx⟩ = χ l • x := by
  have : (dfinsuppEquivRangeSum G).symm ⟨x, mem_range_sumPieces_of_mem_component G hx⟩ = DFinsupp.single l ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]; ext; simp [dfinsuppEquivRangeSum, sumPieces]
  simp [scaleOnRange, this, scaledSumPieces]

open Classical in
noncomputable def scale (χ : (Fin j → ℤ) → k) (x : K) : K :=
  if h : x ∈ LinearMap.range (sumPieces G) then scaleOnRange G χ ⟨x, h⟩ else 0

lemma scale_of_mem_component (χ : (Fin j → ℤ) → k) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) :
    scale G χ x = algebraMap k K (χ l) * x := by
  rw [scale, dif_pos (mem_range_sumPieces_of_mem_component G hx), scaleOnRange_of_mem_component G χ hx, Algebra.smul_def]

lemma scale_add (χ : (Fin j → ℤ) → k) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    scale G χ (x + y) = scale G χ x + scale G χ y := by
  rw [← range_sumPieces] at hx hy
  have hxy := add_mem hx hy
  rw [scale, scale, scale, dif_pos hx, dif_pos hy, dif_pos hxy, ← map_add]; rfl

lemma scale_smul (χ : (Fin j → ℤ) → k) (c : k) {x : K} (hx : x ∈ ⨆ l, G.pc l) :
    scale G χ (c • x) = c • scale G χ x := by
  rw [← range_sumPieces] at hx
  have hcx := Submodule.smul_mem _ c hx
  rw [scale, scale, dif_pos hx, dif_pos hcx, ← map_smul]; rfl

lemma scale_zero (χ : (Fin j → ℤ) → k) : scale G χ 0 = 0 := by
  simpa using scale_of_mem_component G χ (l := 0) (Submodule.zero_mem _)

lemma scale_mem_iSup_component (χ : (Fin j → ℤ) → k) {x : K} (hx : x ∈ ⨆ l, G.pc l) : scale G χ x ∈ ⨆ l, G.pc l := by
  induction hx using Submodule.iSup_induction' with
  | mem l x h =>
    rw [scale_of_mem_component G χ h, ← Algebra.smul_def]
    exact Submodule.mem_iSup_of_mem l (Submodule.smul_mem _ _ h)
  | zero => rw [scale_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => rw [scale_add G χ hx hy]; exact add_mem ihx ihy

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
lemma scale_mul (χ : (Fin j → ℤ) → k) (hχ : ∀ l l', χ (l + l') = χ l * χ l') {x y : K}
    (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) : scale G χ (x * y) = scale G χ x * scale G χ y := by
  induction hx using Submodule.iSup_induction' with
  | mem l x h =>
    induction hy using Submodule.iSup_induction' with
    | mem l' y h' =>
      rw [scale_of_mem_component G χ (G.mul l l' x y h h'), scale_of_mem_component G χ h, scale_of_mem_component G χ h', hχ, map_mul]; ring
    | zero => rw [mul_zero, scale_zero, mul_zero]
    | add y y' hy hy' ihy ihy' =>
      have hx : x ∈ ⨆ l, G.pc l := Submodule.mem_iSup_of_mem l h
      rw [mul_add, scale_add G χ (mul_mem_iSup_component G hx hy) (mul_mem_iSup_component G hx hy'), ihy, ihy',
        scale_add G χ hy hy', mul_add]
  | zero => rw [zero_mul, scale_zero, zero_mul]
  | add x x' hx hx' ihx ihx' =>
    rw [add_mul, scale_add G χ (mul_mem_iSup_component G hx hy) (mul_mem_iSup_component G hx' hy), ihx, ihx',
      scale_add G χ hx hx', add_mul]

lemma scale_scale_of_mul_eq_one (χ χ' : (Fin j → ℤ) → k) (h : ∀ l, χ' l * χ l = 1) {x : K} (hx : x ∈ ⨆ l, G.pc l) :
    scale G χ' (scale G χ x) = x := by
  induction hx using Submodule.iSup_induction' with
  | mem l x hx =>
    have h1 : scale G χ x ∈ G.pc l := by
      rw [scale_of_mem_component G χ hx, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hx
    rw [scale_of_mem_component G χ' h1, scale_of_mem_component G χ hx, ← mul_assoc, ← map_mul, h, map_one, one_mul]
  | zero => rw [scale_zero, scale_zero]
  | add x y hx hy ihx ihy =>
    rw [scale_add G χ hx hy, scale_add G χ' (scale_mem_iSup_component G χ hx) (scale_mem_iSup_component G χ hy), ihx, ihy]

lemma one_mem_iSup_component : (1 : K) ∈ ⨆ l, G.pc l := Submodule.mem_iSup_of_mem 0 G.one

def gradedSubalgebra : Subalgebra k K := (⨆ l, G.pc l).toSubalgebra (one_mem_iSup_component G) (fun _ _ => mul_mem_iSup_component G)

lemma scale_algebraMap (χ : (Fin j → ℤ) → k) (h0 : χ 0 = 1) (c : k) :
    scale G χ (algebraMap k K c) = algebraMap k K c := by
  rw [Algebra.algebraMap_eq_smul_one, scale_smul G χ c (one_mem_iSup_component G), scale_of_mem_component G χ G.one, h0, map_one,
    one_mul]

noncomputable def scalingAlgHom (χ : (Fin j → ℤ) → k) (h0 : χ 0 = 1) (hχ : ∀ l l', χ (l + l') = χ l * χ l') :
    gradedSubalgebra G →ₐ[k] gradedSubalgebra G where
  toFun x := ⟨scale G χ x, scale_mem_iSup_component G χ x.2⟩
  map_one' := Subtype.ext (by simpa using scale_algebraMap G χ h0 1)
  map_mul' x y := Subtype.ext (scale_mul χ hχ x.2 y.2)
  map_zero' := Subtype.ext (scale_zero G χ)
  map_add' x y := Subtype.ext (scale_add G χ x.2 y.2)
  commutes' c := Subtype.ext (scale_algebraMap G χ h0 c)

lemma scalingAlgHom_apply (χ : (Fin j → ℤ) → k) (h0 : χ 0 = 1) (hχ : ∀ l l', χ (l + l') = χ l * χ l')
    (x : gradedSubalgebra G) :
    (scalingAlgHom G χ h0 hχ x : K) = scale G χ x := rfl

noncomputable def scalingAlgEquiv (χ χ' : (Fin j → ℤ) → k) (h0 : χ 0 = 1) (hχ : ∀ l l', χ (l + l') = χ l * χ l')
    (h0' : χ' 0 = 1) (hχ' : ∀ l l', χ' (l + l') = χ' l * χ' l')
    (h : ∀ l, χ' l * χ l = 1) (h' : ∀ l, χ l * χ' l = 1) : gradedSubalgebra G ≃ₐ[k] gradedSubalgebra G :=
  AlgEquiv.ofAlgHom (scalingAlgHom G χ h0 hχ) (scalingAlgHom G χ' h0' hχ')
    (AlgHom.ext fun x => Subtype.ext (scale_scale_of_mul_eq_one G χ' χ h' x.2))
    (AlgHom.ext fun x => Subtype.ext (scale_scale_of_mul_eq_one G χ χ' h x.2))

def character (t : Fin j → kˣ) (l : Fin j → ℤ) : k := ((∏ i, t i ^ l i : kˣ) : k)

lemma character_zero (t : Fin j → kˣ) : character t 0 = 1 := by simp [character]

lemma character_add (t : Fin j → kˣ) (l l' : Fin j → ℤ) : character t (l + l') = character t l * character t l' := by
  simp [character, zpow_add, Finset.prod_mul_distrib]

lemma character_inv_mul (t : Fin j → kˣ) (l : Fin j → ℤ) : character t⁻¹ l * character t l = 1 := by
  rw [character, character, ← Units.val_mul, ← Finset.prod_mul_distrib]; simp

end TorusScaling

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.TorusScaling in
theorem torusActsByAlgEquiv (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : TorusActsByAlgEquiv k := by
  intro K _ _ j G t
  have : IsFractionRing (gradedSubalgebra G) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  let e := scalingAlgEquiv G (character t) (character t⁻¹) (character_zero t) (character_add t) (character_zero t⁻¹) (character_add t⁻¹)
    (character_inv_mul t) (fun l => by rw [mul_comm]; exact character_inv_mul t l)
  let σr : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  have key : ∀ x : gradedSubalgebra G, σr (x : K) = scale G (character t) x := fun x =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K) (L := K) e.toRingEquiv x
  refine ⟨{ σr with commutes' := fun c => ?_ }, fun l f hf => ?_⟩
  · have hc := key (algebraMap k (gradedSubalgebra G) c)
    exact hc.trans (scale_algebraMap G _ (character_zero t) c)
  · have hfB : f ∈ gradedSubalgebra G := Submodule.mem_iSup_of_mem l hf
    have := key ⟨f, hfB⟩
    exact this.trans (scale_of_mem_component G _ hf)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
