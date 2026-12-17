import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialTermNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def normOneMonomialsOfExponent (Z : LaterGaussExtension Y) (β : Fin (Z.m + 1) → ℤ) : Set Ω :=
  {z | ‖z‖ = 1 ∧ ∃ (γ : k) (α : Fin X.C₂.r → ℤ), γ ≠ 0 ∧ z = algebraMap k Ω γ * laurentMonomial Z α β}

def normOneMonomials (Z : LaterGaussExtension Y) : Set Ω := {z | ∃ β, z ∈ normOneMonomialsOfExponent Z β}

theorem one_mem_normOneMonomialsOfExponent (Z : LaterGaussExtension Y) : (1 : Ω) ∈ normOneMonomialsOfExponent Z 0 :=
  ⟨norm_one, 1, 0, one_ne_zero, by rw [map_one, one_mul, laurentMonomial_zero]⟩

theorem mul_mem_normOneMonomialsOfExponent (Z : LaterGaussExtension Y) {β β' : Fin (Z.m + 1) → ℤ} {z z' : Ω} (h : z ∈ normOneMonomialsOfExponent Z β) (h' : z' ∈ normOneMonomialsOfExponent Z β') :
    z * z' ∈ normOneMonomialsOfExponent Z (β + β') := by
  obtain ⟨h1, γ, α, hγ, rfl⟩ := h
  obtain ⟨h1', γ', α', hγ', rfl⟩ := h'
  refine ⟨by rw [norm_mul, h1, h1', one_mul], γ * γ', α + α', mul_ne_zero hγ hγ', ?_⟩
  rw [← laurentMonomial_mul Z α α' β β', map_mul]; ring

def IsZeroOrMulMonomial (Z : LaterGaussExtension Y) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (β : Fin (Z.m + 1) → ℤ) (t : Ω) : Prop :=
  t = 0 ∨ ∃ a ∈ A₂, ∃ z ∈ normOneMonomialsOfExponent Z β, t = a * z

section
variable {Z : LaterGaussExtension Y} {A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}

theorem IsZeroOrMulMonomial.add {β : Fin (Z.m + 1) → ℤ} {t t' : Ω} (h : IsZeroOrMulMonomial Z A₂ β t) (h' : IsZeroOrMulMonomial Z A₂ β t') : IsZeroOrMulMonomial Z A₂ β (t + t') := by
  rcases h with rfl | ⟨a, ha, z, hz, rfl⟩
  · rw [zero_add]; exact h'
  rcases h' with rfl | ⟨a', ha', z', hz', rfl⟩
  · rw [add_zero]; exact Or.inr ⟨a, ha, z, hz, rfl⟩
  obtain ⟨h1, γ, α, hγ, e⟩ := id hz
  obtain ⟨h1', γ', α', hγ', e'⟩ := hz'
  obtain ⟨hα, hn⟩ := exponent_eq_of_norm_laurentMonomial_eq_one Z hγ hγ' (by rw [← e]; exact h1) (by rw [← e']; exact h1')
  subst hα
  have hγ0 : algebraMap k Ω γ ≠ 0 := (map_ne_zero _).2 hγ
  have hζ : normValuation Ω (algebraMap k Ω (γ' / γ)) ≤ 1 := by
    rw [normValuation_apply, map_div₀, nnnorm_div]
    have : ‖algebraMap k Ω γ‖₊ = ‖algebraMap k Ω γ'‖₊ := NNReal.eq (by simpa using hn)
    rw [this, div_self (by rw [← this]; exact nnnorm_ne_zero_iff.2 hγ0)]
  refine Or.inr ⟨a + a' * algebraMap k Ω (γ' / γ), add_mem ha (mul_mem ha' (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one A₂ hζ)),
    z, hz, ?_⟩
  rw [e, e', map_div₀]; field_simp

theorem IsZeroOrMulMonomial.sum {β : Fin (Z.m + 1) → ℤ} {ι : Type*} (s : Finset ι) (F : ι → Ω) (h : ∀ i ∈ s, IsZeroOrMulMonomial Z A₂ β (F i)) :
    IsZeroOrMulMonomial Z A₂ β (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Or.inl rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IsZeroOrMulMonomial.mul {β β' : Fin (Z.m + 1) → ℤ} {t t' : Ω} (h : IsZeroOrMulMonomial Z A₂ β t) (h' : IsZeroOrMulMonomial Z A₂ β' t') :
    IsZeroOrMulMonomial Z A₂ (β + β') (t * t') := by
  rcases h with rfl | ⟨a, ha, z, hz, rfl⟩
  · rw [zero_mul]; exact Or.inl rfl
  rcases h' with rfl | ⟨a', ha', z', hz', rfl⟩
  · rw [mul_zero]; exact Or.inl rfl
  exact Or.inr ⟨a * a', mul_mem ha ha', z * z', mul_mem_normOneMonomialsOfExponent Z hz hz', by ring⟩

theorem IsZeroOrMulMonomial.finsupp_single {β : Fin (Z.m + 1) → ℤ} {t : Ω} (h : IsZeroOrMulMonomial Z A₂ β t) (β' : Fin (Z.m + 1) → ℤ) :
    IsZeroOrMulMonomial Z A₂ β' ((Finsupp.single β t : (Fin (Z.m + 1) → ℤ) →₀ Ω) β') := by
  classical
  rw [Finsupp.single_apply]; split_ifs with hb
  · rw [← hb]; exact h
  · exact Or.inl rfl

end

theorem exists_finsupp_isZeroOrMulMonomial_of_mem_adjoin (Z : LaterGaussExtension Y) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (Z₁ : Set Ω) (hZ₁ : Z₁ ⊆ normOneMonomials Z) :
    ∀ g ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((A₂ : Set Ω) ∪ Z₁), ∃ f : (Fin (Z.m + 1) → ℤ) →₀ Ω,
      (∀ β, IsZeroOrMulMonomial Z A₂ β (f β)) ∧ g = f.sum (fun _ t => t) := by
  classical
  have hA : ∀ x ∈ A₂, IsZeroOrMulMonomial Z A₂ 0 x := fun x hx => Or.inr ⟨x, hx, 1, one_mem_normOneMonomialsOfExponent Z, (mul_one x).symm⟩
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨Finsupp.single 0 x, (hA x hx).finsupp_single, by rw [Finsupp.sum_single_index rfl]⟩
    · obtain ⟨β, hβ⟩ := hZ₁ hx
      exact ⟨Finsupp.single β x, IsZeroOrMulMonomial.finsupp_single (Or.inr ⟨1, one_mem _, x, hβ, (one_mul x).symm⟩),
        by rw [Finsupp.sum_single_index rfl]⟩
  | algebraMap r =>
    exact ⟨Finsupp.single 0 (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω r), (hA _ (A₂.algebraMap_mem r)).finsupp_single,
      by rw [Finsupp.sum_single_index rfl]⟩
  | add x y _ _ hx hy =>
    obtain ⟨f₁, h₁, rfl⟩ := hx
    obtain ⟨f₂, h₂, rfl⟩ := hy
    refine ⟨f₁ + f₂, fun β => ?_, ?_⟩
    · rw [Finsupp.add_apply]; exact (h₁ β).add (h₂ β)
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  | mul x y _ _ hx hy =>
    obtain ⟨f₁, h₁, rfl⟩ := hx
    obtain ⟨f₂, h₂, rfl⟩ := hy
    refine ⟨f₁.sum (fun β t => f₂.sum (fun β' t' => Finsupp.single (β + β') (t * t'))), fun β'' => ?_, ?_⟩
    · rw [Finsupp.sum_apply, Finsupp.sum]
      refine IsZeroOrMulMonomial.sum _ _ (fun β _ => ?_)
      rw [Finsupp.sum_apply, Finsupp.sum]
      exact IsZeroOrMulMonomial.sum _ _ (fun β' _ => ((h₁ β).mul (h₂ β')).finsupp_single β'')
    · rw [Finsupp.sum_sum_index (fun _ => rfl) (fun _ _ _ => rfl)]
      rw [Finsupp.sum_mul]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      dsimp only
      rw [Finsupp.sum_sum_index (h := fun _ t => t) (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.mul_sum]
      refine Finset.sum_congr rfl (fun β' _ => ?_)
      dsimp only
      rw [Finsupp.sum_single_index (h := fun _ t => t) rfl]

theorem norm_coeff_lt_one_of_norm_sum_lt_one (Z : LaterGaussExtension Y) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA : ∀ x ∈ A₂, x ∈ K)
    (f : (Fin (Z.m + 1) → ℤ) →₀ Ω) (hf : ∀ β, IsZeroOrMulMonomial Z A₂ β (f β)) (hg : ‖f.sum (fun _ t => t)‖ < 1) :
    ∀ β, ‖f β‖ < 1 := by
  classical
  intro β
  by_cases hz : f β = 0
  · rw [hz, norm_zero]; exact one_pos
  have hV : ∀ β : Fin (Z.m + 1) → ℤ, ∏ l, allVars Z l ^ β l ≠ 0 :=
    fun β => Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (variables_ne_zero Z l))
  have hc : ∀ β, f β / ∏ l, allVars Z l ^ β l ∈ K := by
    intro β
    rcases hf β with h0 | ⟨a, ha, z, ⟨-, γ, α, -, rfl⟩, e⟩
    · rw [h0, zero_div]; exact zero_mem _
    · have e2 : f β / ∏ l, allVars Z l ^ β l = a * (algebraMap k Ω γ * ∏ j, X.C₂.x j ^ α j) := by
        rw [e, laurentMonomial]; have := hV β; field_simp
      rw [e2]
      exact mul_mem (hA a ha) (mul_mem (K.algebraMap_mem γ) (prod_mem fun j _ => zpow_mem (secondChart_boundaryCoord_mem j) _))
  have hcv : ∀ β, f β / (∏ l, allVars Z l ^ β l) * ∏ l, allVars Z l ^ β l = f β := fun β => div_mul_cancel₀ _ (hV β)
  have := norm_monomial_term_le_norm_sum Z f.support (fun β => f β / ∏ l, allVars Z l ^ β l) (fun β _ => hc β) β
    (Finsupp.mem_support_iff.2 hz)
  simp only [hcv] at this
  exact lt_of_le_of_lt this hg

theorem isFullIn_of_mem_adjoin_of_norm_lt_one (Z : LaterGaussExtension Y) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA : ∀ x ∈ A₂, x ∈ K) (Z₁ : Set Ω)
    (hZ₁ : Z₁ ⊆ normOneMonomials Z) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hMS : ∀ z ∈ normOneMonomials Z, z ∈ S)
    (hA2m : ∀ x ∈ A₂, ‖x‖ < 1 → IsFullIn S x) :
    ∀ g ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((A₂ : Set Ω) ∪ Z₁), ‖g‖ < 1 → IsFullIn S g := by
  intro g hg hg1
  obtain ⟨f, hf, rfl⟩ := exists_finsupp_isZeroOrMulMonomial_of_mem_adjoin Z A₂ Z₁ hZ₁ g hg
  have hco := norm_coeff_lt_one_of_norm_sum_lt_one Z A₂ hA f hf hg1
  rw [Finsupp.sum]
  refine IsFullIn.sum _ _ (fun β _ => ?_)
  rcases hf β with h0 | ⟨a, ha, z, hz, e⟩
  · rw [h0]; exact IsFullIn.zero
  · have ha1 : ‖a‖ < 1 := by
      have := hco β; rw [e, norm_mul, hz.1, mul_one] at this; exact this
    rw [e]; exact (hA2m a ha ha1).mul_right (hMS z ⟨β, hz⟩)

theorem exists_isFullIn_sub_of_mem_adjoin (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (Z₁ G : Set Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hAS : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((A₂ : Set Ω) ∪ Z₁) ≤ S)
    (hG : ∀ x ∈ G, x ∈ (A₂ : Set Ω) ∪ Z₁ ∨ IsFullIn S x) :
    ∀ g ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) G, g ∈ S ∧
      ∃ g₀ ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((A₂ : Set Ω) ∪ Z₁), IsFullIn S (g - g₀) := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hG x hx with h | h
    · exact ⟨hAS (Algebra.subset_adjoin h), x, Algebra.subset_adjoin h, by rw [sub_self]; exact IsFullIn.zero⟩
    · exact ⟨h.mem, 0, zero_mem _, by rw [sub_zero]; exact h⟩
  | algebraMap r =>
    exact ⟨S.algebraMap_mem r, _, Subalgebra.algebraMap_mem _ r, by rw [sub_self]; exact IsFullIn.zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨hxS, x₀, hx₀, hx1⟩ := hx
    obtain ⟨hyS, y₀, hy₀, hy1⟩ := hy
    refine ⟨add_mem hxS hyS, x₀ + y₀, add_mem hx₀ hy₀, ?_⟩
    have : x + y - (x₀ + y₀) = (x - x₀) + (y - y₀) := by ring
    rw [this]; exact hx1.add hy1
  | mul x y _ _ hx hy =>
    obtain ⟨hxS, x₀, hx₀, hx1⟩ := hx
    obtain ⟨hyS, y₀, hy₀, hy1⟩ := hy
    refine ⟨mul_mem hxS hyS, x₀ * y₀, mul_mem hx₀ hy₀, ?_⟩
    have : x * y - x₀ * y₀ = (x - x₀) * y + x₀ * (y - y₀) := by ring
    rw [this]; exact (hx1.mul_right hyS).add (IsFullIn.mul_left (hAS hx₀) hy1)

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
