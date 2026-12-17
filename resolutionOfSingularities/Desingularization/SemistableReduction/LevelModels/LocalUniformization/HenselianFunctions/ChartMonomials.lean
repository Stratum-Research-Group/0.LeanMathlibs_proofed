import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
noncomputable section
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Polynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition

section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

def complementaryParameter (C : ValuationChart w K) : C.R := ⟨C.x0, C.x0_mem.1⟩

def boundaryParameter (C : ValuationChart w K) : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩

def otherParameter (C : ValuationChart w K) : Fin C.c → C.R := fun j => ⟨C.y j, (C.y_mem j).1⟩

def chartMonomial (C : ValuationChart w K) (q : groundValuationRing k w × ℕ × (Fin C.r → ℕ)) : C.R :=
  algebraMap (groundValuationRing k w) C.R q.1 * (complementaryParameter C ^ q.2.1 * ∏ i, boundaryParameter C i ^ q.2.2 i)

def chartMonomialSum (C : ValuationChart w K) (L : List ((groundValuationRing k w × ℕ × (Fin C.r → ℕ)) × C.R)) : C.R := (L.map fun p => p.2 * chartMonomial C p.1).sum

def baseSubalgebra (C : ValuationChart w K) : Subalgebra (groundValuationRing k w) Ω := Algebra.adjoin (groundValuationRing k w) (insert C.x0 (Set.range C.x ∪ Set.range C.W))

def evalSubring (O' : Subring Ω) {n : ℕ} (y : Fin n → Ω) (θ : Ω) : (MvPolynomial (Fin n) O')[X] →+* Ω :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom O'.subtype y) θ
end

section
variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExistsMonomialDecompositionBoundedBySup : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (f : C.R),
  ∃ L : List ((groundValuationRing k w × ℕ × (Fin C.r → ℕ)) × C.R), (∀ p ∈ L, p.1.1 ≠ 0) ∧ f = chartMonomialSum C L ∧
    ∀ M : ℝ≥0, (∀ π, IsInUnitBall w C.R C.x π → w (π f) ≤ M) → ∀ p ∈ L, w (chartMonomial C p.1 : Ω) ≤ M

def ExistsMonomialDecompositionOfBaseRing : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K), ∀ a ∈ baseSubalgebra C,
  ∃ L : List ((groundValuationRing k w × ℕ × (Fin C.r → ℕ)) × C.R), (∀ p ∈ L, p.1.1 ≠ 0 ∧ w (chartMonomial C p.1 : Ω) ≤ w a) ∧ a = (chartMonomialSum C L : Ω)

def ExistsResidueRepresentative : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K), ∀ a ∈ localizationAtCenterSubalgebra w (baseSubalgebra C), ∀ c ∈ localizationAtCenterSubalgebra w (baseSubalgebra C), c ≠ 0 → w a ≤ w c →
  ∃ a' ∈ localizationAtCenterSubalgebra w (baseSubalgebra C), w (a / c - a') < 1

def ExistsUnitMultipleWithBoundedCoefficients : Prop := ∀ (O' : Subring Ω) (n : ℕ) (y : Fin n → Ω) (θ : Ω) (G N : (MvPolynomial (Fin n) O')[X]),
  (∀ a ∈ O', w a ≤ 1) → (∀ a ∈ O', w a = 1 → a⁻¹ ∈ O') →
  (∀ a ∈ O', ∀ c ∈ O', c ≠ 0 → w a ≤ w c → ∃ a' ∈ O', w (a / c - a') < 1) →
  (∀ j, w (y j) < 1) → w θ ≤ 1 → G.Monic → evalSubring O' y θ G = 0 → w (evalSubring O' y θ (derivative G)) = 1 →
  ∃ S F : (MvPolynomial (Fin n) O')[X], w (evalSubring O' y θ S) = 1 ∧ evalSubring O' y θ S * evalSubring O' y θ N = evalSubring O' y θ F ∧
    ∀ M : ℝ≥0, (∀ (y' : Fin n → Ω) (Θ' : Ω), (∀ j, w (y' j) < 1) → w (Θ' - θ) < 1 → evalSubring O' y' Θ' G = 0 →
      w (evalSubring O' y' Θ' N) ≤ M) → ∀ i β, w (((F.coeff i).coeff β : O') : Ω) ≤ M
end

def ExistsCoprimeFactorOfSimpleRoot : Prop := ∀ (κ E : Type u) [Field κ] [Field E] (n : ℕ) (φ : (MvPolynomial (Fin n) κ)[X] →+* E)
  (G : (MvPolynomial (Fin n) κ)[X]), G.Monic → φ G = 0 → φ (derivative G) ≠ 0 →
  ∃ G₁ S : (MvPolynomial (Fin n) κ)[X], G = G₁ * S ∧ φ S ≠ 0 ∧
    (∃ (a b : (MvPolynomial (Fin n) κ)[X]) (ρ : MvPolynomial (Fin n) κ), ρ ≠ 0 ∧ a * G₁ + b * S = Polynomial.C ρ) ∧
    ∀ u : (MvPolynomial (Fin n) κ)[X], ¬ G ∣ S * u →
      ∃ (a b : (MvPolynomial (Fin n) κ)[X]) (η : MvPolynomial (Fin n) κ), η ≠ 0 ∧ a * G₁ + b * u = Polynomial.C η

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem valuation_le_one (C : ValuationChart w K) (f : C.R) : w (f : Ω) ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf : (f : Ω) ∈ localizationAtCenter w B := by rw [← hR]; exact f.2
  obtain ⟨g, hg, h, -, h1, e⟩ := hf
  rw [e, map_div₀, h1, div_one]; exact hB.2.1 g hg

theorem coe_chartMonomial (C : ValuationChart w K) (q : groundValuationRing k w × ℕ × (Fin C.r → ℕ)) :
    (chartMonomial C q : Ω) = algebraMap k Ω q.1 * (C.x0 ^ q.2.1 * ∏ i, C.x i ^ q.2.2 i) := by
  simp only [chartMonomial, Subalgebra.coe_mul, Subalgebra.coe_pow, SubmonoidClass.coe_finsetProd, Subalgebra.coe_algebraMap]
  rfl

theorem isMonomial_chartMonomial (C : ValuationChart w K) (q : groundValuationRing k w × ℕ × (Fin C.r → ℕ)) (hq : q.1 ≠ 0) : C.IsMonomial (chartMonomial C q : Ω) := by
  have hx : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hP : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx i
  have h0 : C.x0 = algebraMap k Ω C.π / ∏ i, C.x i := eq_div_of_mul_eq hP C.prod_eq
  have h1 : ∏ i, C.x i ^ ((q.2.2 i : ℤ) - (q.2.1 : ℤ)) = (∏ i, C.x i ^ q.2.2 i) / (∏ i, C.x i) ^ q.2.1 := by
    simp_rw [zpow_sub₀ (hx _), zpow_natCast]
    rw [Finset.prod_div_distrib, Finset.prod_pow]
  refine ⟨(q.1 : k) * C.π ^ q.2.1, mul_ne_zero (by simpa using hq) (pow_ne_zero _ C.pi_ne), 1, one_mem _, map_one w,
    fun i => (q.2.2 i : ℤ) - (q.2.1 : ℤ), ?_⟩
  rw [coe_chartMonomial, h1, h0, map_mul, map_pow, div_pow]
  ring

theorem chartMonomialSum_div_mem (C : ValuationChart w K) (S : Subalgebra (groundValuationRing k w) Ω) (hC : C.R ≤ S) (μ : Ω) :
    ∀ L : List ((groundValuationRing k w × ℕ × (Fin C.r → ℕ)) × C.R), (∀ p ∈ L, (chartMonomial C p.1 : Ω) / μ ∈ S) → (chartMonomialSum C L : Ω) / μ ∈ S
  | [], _ => by simp [chartMonomialSum]
  | p :: L, h => by
    have ih := chartMonomialSum_div_mem C S hC μ L fun q hq => h q (by simp [hq])
    simp only [chartMonomialSum, List.map_cons, List.sum_cons, Subalgebra.coe_add, Subalgebra.coe_mul, add_div, mul_div_assoc] at ih ⊢
    exact add_mem (mul_mem (hC p.2.2) (h p (by simp))) ih

theorem exists_mem_valuation_chartMonomialSum_le (C : ValuationChart w K) :
    ∀ L : List ((groundValuationRing k w × ℕ × (Fin C.r → ℕ)) × C.R), (chartMonomialSum C L : Ω) ≠ 0 → ∃ p ∈ L, w (chartMonomialSum C L : Ω) ≤ w (chartMonomial C p.1 : Ω)
  | [], h => by simp [chartMonomialSum] at h
  | p :: L, _ => by
    have e : (chartMonomialSum C (p :: L) : Ω) = (p.2 : Ω) * (chartMonomial C p.1 : Ω) + (chartMonomialSum C L : Ω) := by simp [chartMonomialSum]
    have hp : w ((p.2 : Ω) * (chartMonomial C p.1 : Ω)) ≤ w (chartMonomial C p.1 : Ω) := by
      rw [map_mul]; exact mul_le_of_le_one_left' (valuation_le_one C p.2)
    by_cases hb : (chartMonomialSum C L : Ω) = 0
    · exact ⟨p, by simp, by rw [e, hb, add_zero]; exact hp⟩
    · obtain ⟨p', hp', hle⟩ := exists_mem_valuation_chartMonomialSum_le C L hb
      rcases le_max_iff.1 (w.map_add ((p.2 : Ω) * (chartMonomial C p.1 : Ω)) (chartMonomialSum C L : Ω)) with h1 | h1
      · exact ⟨p, by simp, by rw [e]; exact h1.trans hp⟩
      · exact ⟨p', by simp [hp'], by rw [e]; exact h1.trans hle⟩

theorem exists_isToricRefinement_isAdaptedMonomial (hT : ExistsToricRefinement k Ω w) (C : ValuationChart w K) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, C.IsMonomial ψ) :
    ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ (∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ) ∧ ∀ ψ ∈ Ψ, ∀ φ ∈ Ψ, C'.IsAdaptedMonomial (ψ / φ) := by
  obtain ⟨C', hLE, hS, hSd, ⟨e, γ, γ₀, hγ, -, hγ₀, hx0⟩, -, -, hxy, hW, hR⟩ := hT K C Ψ hΨ 0 zero_lt_one
  refine ⟨C', ⟨hLE, fun j => ?_, hxy, hW, hR, fun i => ⟨γ i, 0, Pi.single (e i) 1, (hγ i).2.1, ?_⟩,
    γ₀, 1, 0, hγ₀, by simpa using hx0⟩, hS, hSd⟩
  swap
  · rw [pow_zero, mul_one, Finset.prod_eq_single (e i) (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, pow_one]
    exact (hγ i).2.2
  obtain ⟨i, rfl⟩ := e.surjective j
  have hm : laurentMonomial C.x (Pi.single i 1) = C.x i := by
    unfold laurentMonomial
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, zpow_one]
  refine ⟨(γ i)⁻¹, Pi.single i 1, inv_ne_zero (hγ i).1, ?_⟩
  rw [hm, (hγ i).2.2, map_inv₀, inv_mul_cancel_left₀ ((_root_.map_ne_zero _).2 (hγ i).1)]

theorem monomialOfConstantNormOnBall_of_existsToricRefinement (hT : ExistsToricRefinement k Ω w) (hD : ExistsMonomialDecompositionBoundedBySup k Ω w) : MonomialOfConstantNormOnBall k Ω w := by
  classical
  intro K C s₁ s₂ h₁ h₂
  choose L hL0 hLe hLM using fun f : C.R => hD K C f
  set S : Finset C.R := s₁ ∪ s₂.image Prod.fst
  set Ψ : Finset Ω := S.biUnion (fun g => (L g).toFinset.image fun p => (chartMonomial C p.1 : Ω)) ∪
    s₂.image fun p => algebraMap k Ω p.2.1 * laurentMonomial C.x p.2.2
  have hmono : ∀ ψ ∈ Ψ, C.IsMonomial ψ := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with hψ | hψ
    · obtain ⟨g, -, hψ⟩ := Finset.mem_biUnion.1 hψ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hψ
      exact isMonomial_chartMonomial C _ (hL0 g p (List.mem_toFinset.1 hp))
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hψ
      exact ⟨p.2.1, (h₂ p hp).1, 1, one_mem _, map_one w, p.2.2, by rw [mul_one]; rfl⟩
  obtain ⟨C', hTR, hS, hSd⟩ := exists_isToricRefinement_isAdaptedMonomial hT C Ψ hmono
  have hRR : C.R ≤ C'.R := hTR.1.1.1
  have hqΨ : ∀ g ∈ S, ∀ p ∈ L g, (chartMonomial C p.1 : Ω) ∈ Ψ := fun g hg p hp =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2 ⟨p, List.mem_toFinset.2 hp, rfl⟩⟩)
  refine ⟨C', hTR, ?_, ?_⟩
  · intro g hg
    have hgS : g ∈ S := Finset.mem_union_left _ hg
    obtain ⟨hg0, hgc⟩ := h₁ g hg
    have hM := hLM g (w (g : Ω)) fun π hπ => (hgc π hπ).le
    obtain ⟨p₀, hp₀, hge⟩ := exists_mem_valuation_chartMonomialSum_le C (L g) (by rw [← hLe g]; exact hg0)
    rw [← hLe g] at hge
    set μ : Ω := (chartMonomial C p₀.1 : Ω)
    have hμw : w μ = w (g : Ω) := le_antisymm (hM p₀ hp₀) hge
    have hμ0 : μ ≠ 0 := (w.ne_zero_iff).1 (by rw [hμw]; exact (w.ne_zero_iff).2 hg0)
    have hu : (g : Ω) / μ ∈ C'.R := by
      have := chartMonomialSum_div_mem C C'.R hRR μ (L g) fun p hp => (hSd _ (hqΨ g hgS p hp) _ (hqΨ g hgS p₀ hp₀)).2.1 (by
        rw [map_div₀, hμw]
        exact div_le_one_of_le₀ (hM p hp) zero_le)
      rwa [← hLe g] at this
    have hwu : w ((g : Ω) / μ) = 1 := by rw [map_div₀, hμw, div_self ((w.ne_zero_iff).2 hg0)]
    have e1 : (g : Ω) = μ * ((g : Ω) / μ) := by field_simp
    obtain ⟨⟨γ, hγ, e, he, hwe, b, hb⟩, -, hfull⟩ := hS _ (hqΨ g hgS p₀ hp₀)
    refine ⟨⟨γ, hγ, e * ((g : Ω) / μ), mul_mem he hu, by rw [map_mul, hwu, hwe, one_mul], b, ?_⟩, fun _ => hRR g.2,
      fun hlt1 => ?_⟩
    · have hb' : μ = algebraMap k Ω γ * e * ∏ i, C'.x i ^ b i := hb
      calc (g : Ω) = μ * ((g : Ω) / μ) := e1
        _ = (algebraMap k Ω γ * e * ∏ i, C'.x i ^ b i) * ((g : Ω) / μ) := by rw [← hb']
        _ = _ := by ring
    · obtain ⟨ϖ, hϖ, g', hg', e2⟩ := hfull (by rw [hμw]; exact hlt1)
      have e2' : μ = algebraMap k Ω ϖ * g' := e2
      refine ⟨ϖ, hϖ, g' * ((g : Ω) / μ), mul_mem hg' hu, ?_⟩
      calc (g : Ω) = μ * ((g : Ω) / μ) := e1
        _ = (algebraMap k Ω ϖ * g') * ((g : Ω) / μ) := by rw [← e2']
        _ = _ := by ring
  · intro p hp
    have hfS : p.1 ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    have hmΨ : algebraMap k Ω p.2.1 * laurentMonomial C.x p.2.2 ∈ Ψ :=
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩)
    have hM := hLM p.1 _ (h₂ p hp).2
    have := chartMonomialSum_div_mem C C'.R hRR (algebraMap k Ω p.2.1 * laurentMonomial C.x p.2.2) (L p.1) fun q hq =>
      (hSd _ (hqΨ _ hfS q hq) _ hmΨ).2.1 (by
        rw [map_div₀]
        exact div_le_one_of_le₀ (hM q hq) zero_le)
    rwa [← hLe p.1] at this

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
