import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleSeriesMaps
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement

def IsAutomorphismInvariant : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    (τ : Fin j → series j P), IsAutomorphism τ → ∃ τ' : Fin j → series j P, IsAdmissible τ' ∧ comp τ τ' = id ∧ comp τ' τ = id

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma identity_eq : (id : Fin j → series j P) = fun m => X m := rfl

lemma admissible_of_mem {Δ : Set (Fin j → series j P)} {ρ : ℝ} (hΔ : FreeFiniteAction Δ ρ) {δ : Fin j → series j P}
    (hδ : δ ∈ Δ) : IsAdmissible δ := admissible_of_isAutomorphism (hΔ.aut δ hδ).1

lemma comp_mem {Δ : Set (Fin j → series j P)} {ρ : ℝ} (hΔ : FreeFiniteAction Δ ρ) {δ ε : Fin j → series j P}
    (hδ : δ ∈ Δ) (hε : ε ∈ Δ) : comp δ ε ∈ Δ := hΔ.mul δ hδ ε hε

lemma inv_mem (hinv : IsAutomorphismInvariant.{u}) {Δ : Set (Fin j → series j P)} {ρ : ℝ} (hΔ : FreeFiniteAction Δ ρ)
    {δ : Fin j → series j P} (hδ : δ ∈ Δ) : ∃ ε ∈ Δ, comp δ ε = id ∧ comp ε δ = id := by
  obtain ⟨δi, hδi, h1, h2⟩ := hinv j P δ (hΔ.aut δ hδ).1
  have hadδ := admissible_of_mem hΔ hδ
  have key : ∀ e ∈ Δ, comp δi (comp δ e) = e := fun e he => by
    rw [comp_assoc hδi hadδ (admissible_of_mem hΔ he), h2, id_comp]
  have hinj : Set.InjOn (comp δ) Δ := by
    intro ε hε ε' hε' he
    rw [← key ε hε, ← key ε' hε', he]
  have hmaps : Set.MapsTo (comp δ) Δ Δ := fun ε hε => comp_mem hΔ hδ hε
  have hbij := (hΔ.fin.injOn_iff_bijOn_of_mapsTo hmaps).1 hinj
  obtain ⟨ε, hε, he⟩ := hbij.surjOn hΔ.one
  have he' : comp δ ε = id := he
  refine ⟨ε, hε, he', ?_⟩
  have hεi : ε = δi := by
    have hc := comp_assoc hδi hadδ (admissible_of_mem hΔ hε)
    rw [he', comp_id, h2, id_comp] at hc
    exact hc.symm
  rw [hεi, h2]

end

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_mul_sub_mul_le {a b c d : P} {t : ℝ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) (h1 : ‖b - d‖ ≤ t)
    (h2 : ‖a - c‖ ≤ t) : ‖a * b - c * d‖ ≤ t := by
  have e : a * b - c * d = a * (b - d) + (a - c) * d := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg (b - d)]
  · rw [norm_mul]; nlinarith [norm_nonneg d, norm_nonneg (a - c)]

lemma norm_pow_sub_pow_le {x y : P} {t : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ ≤ t)
    (ht : 0 ≤ t) : ∀ n : ℕ, ‖x ^ n - y ^ n‖ ≤ t
  | 0 => by simpa using ht
  | n + 1 => by
    rw [pow_succ', pow_succ']
    exact norm_mul_sub_mul_le hx (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy)
      (norm_pow_sub_pow_le hx hy h ht n) h

lemma norm_monomial_sub_le {x y : σ → P} {t : ℝ} (hx : ∀ l, ‖x l‖ ≤ 1) (hy : ∀ l, ‖y l‖ ≤ 1)
    (h : ∀ l, ‖x l - y l‖ ≤ t) (ht : 0 ≤ t) (I : σ →₀ ℕ) : ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial x I - Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial y I‖ ≤ t := by
  classical
  induction I using Finsupp.induction with
  | zero => simpa [monomial_zero] using ht
  | single_add a b f _ _ ih =>
    rw [monomial_add, monomial_add, monomial_single, monomial_single]
    refine norm_mul_sub_mul_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx a)) ?_ ih
      (norm_pow_sub_pow_le (hx a) (hy a) (h a) ht b)
    have hm := norm_monomial_le zero_le_one hy f
    simpa using hm

variable [CompleteSpace P]

lemma lipschitzWith {j : ℕ} {g : series j P} (hg : ∀ I, ‖coeff I g‖ ≤ 1) {x y : Fin j → P} (hx : ∀ l, ‖x l‖ < 1)
    (hy : ∀ l, ‖y l‖ < 1) {t : ℝ} (ht : 0 ≤ t) (h : ∀ l, ‖x l - y l‖ ≤ t) :
    ‖evalAt x g - evalAt y g‖ ≤ t := by
  have hb : IsBounded g := ⟨1, hg⟩
  have s1 := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.summable_eval hx hb
  have s2 := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.summable_eval hy hb
  have e : ∑' I, (coeff I g * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial x I - coeff I g * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial y I) =
      ∑' I, coeff I g * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial x I - ∑' I, coeff I g * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial y I := (s1.hasSum.sub s2.hasSum).tsum_eq
  rw [eval_eq_tsum, eval_eq_tsum, ← e]
  refine norm_tsum_le_of_le ht fun I => ?_
  rw [← mul_sub, norm_mul]
  have hm := norm_monomial_sub_le (fun l => (hx l).le) (fun l => (hy l).le) h ht I
  nlinarith [norm_nonneg (coeff I g), norm_nonneg (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial x I - Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial y I), hg I]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isBounded_jacobian {F : Fin j → series j P} (hF : ∀ x, IsBounded (F x)) : IsBounded (jacobian F) := by
  let M : Matrix (Fin j) (Fin j) (boundedSubring (Fin j) P) :=
    Matrix.of fun x b => ⟨pairing b (F x), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.isBounded_pderiv (hF x) b⟩
  have h1 : jacobian F = (boundedSubring (Fin j) P).subtype M.det := by
    rw [RingHom.map_det]; rfl
  rw [h1]; exact (M.det).2

variable [CompleteSpace P]

lemma jacobian_comp {τ σ : Fin j → series j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) :
    jacobian (comp τ σ) = comparison τ (jacobian σ) * jacobian τ := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_admissible_rep hτ hσ (zero_mem_disk (P := P))
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.jacobian_comp hτ' hσ' h0 h1

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement
