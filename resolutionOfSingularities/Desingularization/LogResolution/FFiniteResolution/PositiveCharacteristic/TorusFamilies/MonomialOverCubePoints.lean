import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialOverCube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartRadical
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
universe u

def MonomialOverCubePoints (k : Type u) [Field k] : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (i : K →ₐ[k] K') (ι : Type) [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra k K) (π : IdealSheaf k K) (g : K)
  (π' : IdealSheaf k K'), IsCubeVariables i v N → IsPoint R → g ∈ R → g ≠ 0 → π R = spanIn R {g} → IsLogRegular π R →
  ∀ R' ∈ spec (cubeChartOfGenerator i R g v N), IsPoint R' → Dominates R' (R.map i) → π' R' = spanIn R' {i g} → MonomialOverCube i v π π' R R'

section
variable (k : Type u) [Field k]

theorem CubePointGoodOfGood.monomialOverCube_of_isLogRegular [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k) (hCS : LogChartSaturatedBaseChange k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k)
    (hMonomialsMemMono : MonomialsMemMono k)
    {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (m : ℕ) (v : Fin m → K')
    (N : Fin m → ℕ) (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (R : Subalgebra k K) (π : IdealSheaf k K) (g : K) (π' : IdealSheaf k K') (hRpt : IsPoint R) (hgR : g ∈ R) (hg0 : g ≠ 0)
    (hπR : π R = spanIn R {g}) (hgood : IsLogRegular π R) (R' : Subalgebra k K') (hR' : R' ∈ spec (cubeChartOfGenerator i R g v N))
    (hPt' : IsPoint R') (hdom : Dominates R' (R.map i)) (hπ' : π' R' = spanIn R' {i g}) : MonomialOverCube i v π π' R R' := by
  obtain ⟨C⟩ := hgood
  have hπsub : π R ⊆ R := by rw [hπR]; exact spanIn_subset R (Set.singleton_subset_iff.2 hgR)
  have hfrac : ∀ a : Fin C.r → ℤ, ∃ n ∈ monomials π R, ∃ n' ∈ monomials π R, laurentMonomial C.e a = n / n' := by
    intro a
    have ha : a ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := by rw [C.gen]; trivial
    have : ∃ q ∈ C.Q, ∃ q' ∈ C.Q, a + q' = q := by
      induction ha using AddSubgroup.closure_induction with
      | mem x hx => exact ⟨x, hx, 0, zero_mem _, add_zero x⟩
      | zero => exact ⟨0, zero_mem _, 0, zero_mem _, add_zero 0⟩
      | add x y _ _ hx hy =>
        obtain ⟨q, hq, q', hq', e⟩ := hx
        obtain ⟨t, ht, t', ht', e'⟩ := hy
        exact ⟨q + t, add_mem hq ht, q' + t', add_mem hq' ht', by rw [← e, ← e']; abel⟩
      | neg x _ hx =>
        obtain ⟨q, hq, q', hq', e⟩ := hx
        exact ⟨q', hq', q, hq, by rw [← e]; abel⟩
    obtain ⟨q, hq, q', hq', e⟩ := this
    refine ⟨_, (hMonomialsMemMono K π R hRpt hπsub C q hq).1, _, (hMonomialsMemMono K π R hRpt hπsub C q' hq').1, ?_⟩
    rw [← e, laurentMonomial_add, mul_div_cancel_right₀ _ (laurentMonomial_ne_zero _ _)]
  let π₀ : IdealSheaf k K := fun S => spanIn S {g}
  let C₀ : LogCoordinates R (π₀ R) := logCoordOfRadEq C (by rw [hπR])
  have hgMono : g ∈ monomials π₀ R := by
    refine ⟨hgR, hg0, fun x hx => ⟨spanIn_subset R (Set.singleton_subset_iff.2 hgR) hx, 1, ?_⟩⟩
    rw [pow_one]; exact hx
  obtain ⟨a, haQ, hu⟩ := hMonomialDivUnitMulMonomial K π₀ R hRpt C₀ g hgMono
  set u := g / laurentMonomial C₀.e a with hudef
  have hgu : g = u * laurentMonomial C₀.e a := by rw [hudef, div_mul_cancel₀ _ (laurentMonomial_ne_zero _ _)]
  obtain ⟨A, hA, hRA⟩ := hRpt
  obtain ⟨f, hfA, hfU, hT⟩ := hB.spread hRA (T := {g, u}) (Set.toFinite _)
    (by rintro x (rfl | rfl); exacts [hgR, hu.1])
  have hA' := hB.away_chart hA hfA hfU.2.1
  have hRA' : R ∈ spec (localizationAway A f) := by rw [hA'.2]; exact ⟨hRA, hfU⟩
  obtain ⟨s, hsA', hsU, a₀, hLC⟩ := hGC K π₀ (localizationAway A f) R hA'.1 hRA'
    ⟨{g}, Set.finite_singleton g, ⟨Set.singleton_subset_iff.2 (hT (by simp)), fun _ _ => rfl⟩⟩ C₀
  have hA1 := hB.away_chart hA'.1 hsA' hsU.2.1
  have hRA1 : R ∈ spec (localizationAway (localizationAway A f) s) := by rw [hA1.2]; exact ⟨hRA', hsU⟩
  have hA'A1 : localizationAway A f ≤ localizationAway (localizationAway A f) s := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have huA1 : u ∈ localizationAway (localizationAway A f) s := hA'A1 (hT (by simp))
  have hLCc := hLC
  obtain ⟨-, -, -, -, hPG, -, ha₀Q, -, hrad⟩ := hLCc
  have hQA1 : ∀ q ∈ C₀.Q, laurentMonomial C₀.e q ∈ localizationAway (localizationAway A f) s :=
    fun q hq => hPG.2.1 (Or.inl (Or.inl ⟨q, hq, rfl⟩))
  have hv0 : ∀ b, v b ≠ 0 := fun b => hv.ne_zero b
  have hLC1 := isLogChart_cubeBase hB i v hv hgen hv0 hLC
  let π₂ : IdealSheaf k K' := fun S => spanIn S {i g}
  obtain ⟨-, hLC3⟩ := hCS K' _ π₂ (cubeBase i (localizationAway (localizationAway A f) s) v) (C₀.r + m) C₀.c C₀.d (appendUnits i C₀.e v hv0) (prodNonnegExponents m C₀.Q)
    (cubeChartMonoid C₀.Q a N) (i ∘ C₀.y) (i ∘ C₀.W) (Fin.append a₀ 1) hLC1 (prodNonnegExponents_le_cubeChartMonoid _ _ _) (cubeChartMonoid_fg C₀.fg a N) (mem_saturation_of_nsmul_mem _)
    (radicalIn_spanIn_map_eq_of_mem_spec_cubeChart hB i v hv0 N hQA1 haQ ha₀Q huA1 hgu hrad)
  have hR'A3 : R' ∈ spec (cubeChart i (localizationAway (localizationAway A f) s) C₀.e v hv0 C₀.Q a N) :=
    mem_spec_cubeChart_of_dominates hB i v hv0 N hRA1 hQA1 haQ hu hgu hLC3.1 hR' hdom
  obtain ⟨C', φ, hφ, -, -, hφu, -⟩ := hCG K' π₂ _ _ _ _ _ _ _ _ _ hLC3 R' hR'A3
  obtain ⟨hle, hloc⟩ := (hB.spec_iff.1 hR'A3).2
  have hform : ∀ q : Fin (C₀.r + m) → ℤ, ∃ n ∈ monomials π R, ∃ n' ∈ monomials π R, ∃ l : Fin m → ℤ,
      laurentMonomial (appendUnits i C₀.e v hv0) q = i (n / n') * ∏ b, v b ^ l b := fun q => by
    obtain ⟨n, hn, n', hn', e⟩ := hfrac fun j => q (Fin.castAdd m j)
    exact ⟨n, hn, n', hn', _, by rw [laurentMonomial_appendUnits, ← e]; rfl⟩
  have hA1R : localizationAway (localizationAway A f) s ≤ R := le_of_mem_spec hB hRA1
  have hsub : cubeChart i (localizationAway (localizationAway A f) s) C₀.e v hv0 C₀.Q a N ≤ Algebra.adjoin k (i '' (R : Set K) ∪
      {x | x ∈ R' ∧ ∃ n ∈ monomials π R, ∃ n' ∈ monomials π R, ∃ l : Fin m → ℤ, x = i (n / n') * ∏ b, v b ^ l b}) := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨q, hq, rfl⟩)
    · refine Algebra.adjoin_le (S := Algebra.adjoin k _) ?_ hx
      rintro x (⟨x, hx, rfl⟩ | ⟨b, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl ⟨x, hA1R hx, rfl⟩)
      · refine Algebra.subset_adjoin (Or.inr ⟨hle (Algebra.subset_adjoin (Or.inl
          (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)))), g, ?_, g, ?_, Pi.single b 1, ?_⟩)
        · unfold monomials at hgMono ⊢; rw [hπR]; exact hgMono
        · unfold monomials at hgMono ⊢; rw [hπR]; exact hgMono
        · rw [div_self hg0, map_one, one_mul, Finset.prod_eq_single b (fun c _ hc => by simp [hc]) (by simp)]; simp
    · exact Algebra.subset_adjoin (Or.inr ⟨hle (Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)), hform q⟩)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc x hx
    exact ⟨a, hsub ha, b, hsub hb, hu.2.2, rfl⟩
  · have hx2 : x ∈ monomials π₂ R' := by unfold monomials at hx ⊢; rw [hπ'] at hx; exact hx
    obtain ⟨a'', -, hu⟩ := hMonomialDivUnitMulMonomial K' π₂ R' hPt' C' x hx2
    obtain ⟨q, rfl⟩ := hφ a''
    obtain ⟨n, hn, n', hn', l, e⟩ := hform q
    refine ⟨n, hn, n', hn', l, ?_⟩
    have h0 : laurentMonomial C'.e (φ q) ≠ 0 := laurentMonomial_ne_zero _ _
    have h0' : laurentMonomial (appendUnits i C₀.e v hv0) q ≠ 0 := laurentMonomial_ne_zero _ _
    have e2 : x / laurentMonomial (appendUnits i C₀.e v hv0) q = x / laurentMonomial C'.e (φ q) * (laurentMonomial (appendUnits i C₀.e v hv0) q / laurentMonomial C'.e (φ q))⁻¹ := by
      field_simp
    rw [← e, e2]
    exact RationalScaling.isUnitIn_mul hu (RationalScaling.isUnitIn_inv (hφu q))

theorem monomialOverCubePoints_of_logChartProperties [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k) (hCS : LogChartSaturatedBaseChange k) (hCG : LogChartPointHasLogCoord k)
    (hMonomialDivUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : MonomialsMemMono k) : MonomialOverCubePoints k := by
  intro K K' _ _ _ _ i ι _ v N R π g π' hQV hRpt hgR hg0 hπR hgood R' hR' hPt' hdom hπ'
  classical
  let σ := Fintype.equivFin ι
  have hrv : Set.range (v ∘ σ.symm) = Set.range v := σ.symm.surjective.range_comp v
  have hq : cubeChartOfGenerator i R g v N = cubeChartOfGenerator i R g (v ∘ σ.symm) (N ∘ σ.symm) := by
    unfold cubeChartOfGenerator
    rw [hrv]
    have : Set.range (fun b => i g ^ (N ∘ σ.symm) b / (v ∘ σ.symm) b) = Set.range (fun a => i g ^ N a / v a) :=
      σ.symm.surjective.range_comp (fun a => i g ^ N a / v a)
    rw [this]
  have H := monomialOverCube_of_isLogRegular k hB hGC hCS hCG hMonomialDivUnitMulMonomial hMonomialsMemMono i _ (v ∘ σ.symm) (N ∘ σ.symm) (hQV.2.1.comp _ σ.symm.injective)
    (by rw [hrv]; exact hQV.2.2) R π g π' hRpt hgR hg0 hπR hgood R' (hq ▸ hR') hPt' hdom hπ'
  have hp : ∀ l : Fin (Fintype.card ι) → ℤ, ∏ b, (v ∘ σ.symm) b ^ l b = ∏ b, v b ^ l (σ b) := fun l =>
    (Fintype.prod_equiv σ _ _ fun b => by simp).symm
  have hle : Algebra.adjoin k (i '' (R : Set K) ∪ {x | x ∈ R' ∧ ∃ n ∈ monomials π R, ∃ n' ∈ monomials π R,
      ∃ l : Fin (Fintype.card ι) → ℤ, x = i (n / n') * ∏ b, (v ∘ σ.symm) b ^ l b}) ≤ Algebra.adjoin k (i '' (R : Set K) ∪
      {x | x ∈ R' ∧ ∃ n ∈ monomials π R, ∃ n' ∈ monomials π R, ∃ l : ι → ℤ, x = i (n / n') * ∏ b, v b ^ l b}) :=
    Algebra.adjoin_mono (Set.union_subset_union_right _ fun x ⟨h1, n, hn, n', hn', l, e⟩ =>
      ⟨h1, n, hn, n', hn', fun b => l (σ b), e.trans (by rw [hp])⟩)
  refine ⟨fun f hf => ?_, fun m hm => ?_⟩
  · obtain ⟨a, ha, b, hb, h⟩ := H.1 f hf
    exact ⟨a, hle ha, b, hle hb, h⟩
  · obtain ⟨n, hn, n', hn', l, h⟩ := H.2 m hm
    exact ⟨n, hn, n', hn', fun b => l (σ b), by rw [← hp]; exact h⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
