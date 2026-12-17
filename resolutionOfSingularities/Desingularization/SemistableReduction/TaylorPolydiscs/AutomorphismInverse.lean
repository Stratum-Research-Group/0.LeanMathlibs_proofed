import Desingularization.SemistableReduction.TaylorPolydiscs.IntegralMapToOpenPolydisc
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement

def AutomorphismHasInverse : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ → ∃ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, IsIntegralMapToOpenPolydisc τ' ∧ comp τ τ' = idTuple ∧ comp τ' τ = idTuple

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma idTuple_eq_X : (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = fun m => X m := rfl

lemma isIntegralMapToOpenPolydisc_of_mem {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} (hΔ : IsFreeAutGroup Δ ρ) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hδ : δ ∈ Δ) : IsIntegralMapToOpenPolydisc δ := isIntegralMapToOpenPolydisc_of_isAutomorphism (hΔ.aut δ hδ).1

lemma comp_mem {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} (hΔ : IsFreeAutGroup Δ ρ) {δ ε : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hδ : δ ∈ Δ) (hε : ε ∈ Δ) : comp δ ε ∈ Δ := hΔ.mul δ hδ ε hε

lemma exists_inverse_mem_of_isFreeAutGroup (hinv : AutomorphismHasInverse.{u}) {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} (hΔ : IsFreeAutGroup Δ ρ)
    {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : δ ∈ Δ) : ∃ ε ∈ Δ, comp δ ε = idTuple ∧ comp ε δ = idTuple := by
  obtain ⟨δi, hδi, h1, h2⟩ := hinv j P δ (hΔ.aut δ hδ).1
  have hadδ := isIntegralMapToOpenPolydisc_of_mem hΔ hδ
  have key : ∀ e ∈ Δ, comp δi (comp δ e) = e := fun e he => by
    rw [comp_assoc hδi hadδ (isIntegralMapToOpenPolydisc_of_mem hΔ he), h2, idTuple_comp]
  have hinj : Set.InjOn (comp δ) Δ := by
    intro ε hε ε' hε' he
    rw [← key ε hε, ← key ε' hε', he]
  have hmaps : Set.MapsTo (comp δ) Δ Δ := fun ε hε => comp_mem hΔ hδ hε
  have hbij := (hΔ.fin.injOn_iff_bijOn_of_mapsTo hmaps).1 hinj
  obtain ⟨ε, hε, he⟩ := hbij.surjOn hΔ.one
  have he' : comp δ ε = idTuple := he
  refine ⟨ε, hε, he', ?_⟩
  have hεi : ε = δi := by
    have h3 := comp_assoc hδi hadδ (isIntegralMapToOpenPolydisc_of_mem hΔ hε)
    rw [he', comp_idTuple, h2, idTuple_comp] at h3
    exact h3.symm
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

lemma norm_mono_sub_mono_le {x y : σ → P} {t : ℝ} (hx : ∀ l, ‖x l‖ ≤ 1) (hy : ∀ l, ‖y l‖ ≤ 1)
    (h : ∀ l, ‖x l - y l‖ ≤ t) (ht : 0 ≤ t) (I : σ →₀ ℕ) : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ ≤ t := by
  classical
  induction I using Finsupp.induction with
  | zero => simpa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero] using ht
  | single_add a b f _ _ ih =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single]
    refine norm_mul_sub_mul_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx a)) ?_ ih
      (norm_pow_sub_pow_le (hx a) (hy a) (h a) ht b)
    have hm := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one hy f
    simpa using hm

variable [CompleteSpace P]

lemma norm_evalAt_sub_evalAt_le {j : ℕ} {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : ∀ I, ‖coeff I g‖ ≤ 1) {x y : Fin j → P} (hx : ∀ l, ‖x l‖ < 1)
    (hy : ∀ l, ‖y l‖ < 1) {t : ℝ} (ht : 0 ≤ t) (h : ∀ l, ‖x l - y l‖ ≤ t) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum x g - Desingularization.NonarchimedeanAnalysis.evalTsum y g‖ ≤ t := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨1, hg⟩
  have s1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hx hb
  have s2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hy hb
  have e : ∑' I, (coeff I g * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I - coeff I g * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I) =
      ∑' I, coeff I g * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I - ∑' I, coeff I g * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I := (s1.hasSum.sub s2.hasSum).tsum_eq
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← e]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le ht fun I => ?_
  rw [← mul_sub, norm_mul]
  have hm := norm_mono_sub_mono_le (fun l => (hx l).le) (fun l => (hy l).le) h ht I
  nlinarith [norm_nonneg (coeff I g), norm_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I), hg I]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isBdd_jac_of_forall_isBdd {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F x)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) := by
  let M : Matrix (Fin j) (Fin j) (boundedSubring (Fin j) P) :=
    Matrix.of fun x b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hF x) b⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F = (boundedSubring (Fin j) P).subtype M.det := by
    rw [RingHom.map_det]; rfl
  rw [h1]; exact (M.det).2

variable [CompleteSpace P]

lemma jac_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralMapToOpenPolydisc τ) (hσ : IsIntegralMapToOpenPolydisc σ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (comp τ σ) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ) * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_radius_lt_one_of_isIntegralMapToOpenPolydisc hτ hσ (memOpenPolydisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hτ' hσ' h0 h1

end

end Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement
