import Desingularization.SemistableReduction.LogChartAlgebra.MulIntegralUnitSeries
import Desingularization.SemistableReduction.LogChartAlgebra.MonoidMonomials
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
namespace IntegralUnitSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem exists_mul_mem_of_mem_adjoin {U : Set K} {D : Subalgebra k K} (hU1 : (1 : K) ∈ U) (hUm : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U)
    (hUD : U ⊆ D) {G : Set K} (hG : ∀ g ∈ G, ∃ u ∈ U, u * g ∈ D) : ∀ x ∈ Algebra.adjoin k G, ∃ u ∈ U, u * x ∈ D := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap c => exact ⟨1, hU1, by rw [one_mul]; exact D.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, hux⟩ := hx
    obtain ⟨v, hv, hvy⟩ := hy
    refine ⟨u * v, hUm _ hu _ hv, ?_⟩
    rw [show u * v * (x + y) = v * (u * x) + u * (v * y) by ring]
    exact D.add_mem (D.mul_mem (hUD hv) hux) (D.mul_mem (hUD hu) hvy)
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, hux⟩ := hx
    obtain ⟨v, hv, hvy⟩ := hy
    refine ⟨u * v, hUm _ hu _ hv, ?_⟩
    rw [show u * v * (x * y) = (u * x) * (v * y) by ring]
    exact D.mul_mem hux hvy

theorem hasCoeffsIn_of_mem_spec_normalizedBlowupChart (hB : SubalgebraSpectrumProperties k) (hCS : LogChartSaturatedExtension k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {A' R : Subalgebra k K} {r c d : ℕ}
    {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : IsEtaleLogChart π A' e Q y W a₀) (hR : R ∈ Desingularization.LogRegularModels.spec A')
    (τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) (hτ : IsTaylorMap (k := k) e y W 1 τ)
    (hτA : ∀ f ∈ A', HasCoeffsIn (A' : Set K) (τ f))
    {T : Set K} (hTf : T.Finite) (ex : K → (Fin r → ℤ)) (hex : ∀ t ∈ T, ex t ∈ Q ∧ t = laurentMonomial e (ex t))
    {s : K} (hs : s ∈ T) {R' : Subalgebra k K} (hR' : R' ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R T s)) :
    ∀ x ∈ R', HasCoeffsIn (R' : Set K) (τ x) := by
  classical
  have hRloc : IsLocalizationOf A' R := (hB.spec_iff.mp hR).2
  have hR'loc : IsLocalizationOf (normalizedBlowupChart R T s) R' := (hB.spec_iff.mp hR').2
  obtain ⟨Gq, hGq, -⟩ := hLC.2.1.exists_minimal_closure_eq
  let Q₁ : AddSubmonoid (Fin r → ℤ) :=
    AddSubmonoid.closure ((Gq : Set (Fin r → ℤ)) ∪ (fun t => ex t - ex s) '' T)
  have hQQ₁ : Q ≤ Q₁ := by rw [← hGq]; exact AddSubmonoid.closure_mono Set.subset_union_left
  have hfin : ((Gq : Set (Fin r → ℤ)) ∪ (fun t => ex t - ex s) '' T).Finite :=
    Gq.finite_toSet.union (hTf.image _)
  have hQ₁fg : Q₁.FG := (AddSubmonoid.fg_iff _).2 ⟨_, rfl, hfin⟩
  let Q' := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q₁
  have hQQ' : Q ≤ Q' := le_trans hQQ₁ (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q₁)
  let D := Algebra.adjoin k ((A' : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})
  have hDn : IsNormal D := (hCS K π (fun _ => ({laurentMonomial e a₀} : Set K)) A' r c d e Q Q' y W a₀ hLC hQQ'
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation Q₁ hQ₁fg) (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem Q₁) (fun _ _ => rfl)).1
  have hA'D : A' ≤ D := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hmD : ∀ a ∈ Q', laurentMonomial e a ∈ D := fun a ha => Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)
  have hτD : ∀ f ∈ D, HasCoeffsIn (D : Set K) (τ f) := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨a, ha, rfl⟩
      · exact fun n => hA'D (hτA x hx n)
      · exact hasCoeffsIn_of_isMulIntegralUnitSeries (isMulIntegralUnitSeries_laurentMonomial e (fun i => Sum.inl i) hτ.2.1 a) D (hmD a ha)
    | algebraMap c => exact fun n => hA'D (hτA _ (A'.algebraMap_mem c) n)
    | add x y _ _ hx hy => intro n; rw [map_add, map_add]; exact D.add_mem (hx n) (hy n)
    | mul x y _ _ hx hy => rw [map_mul]; exact RestrictedCoeffs.hasCoeffsIn_mul D hx hy
  let A₀ := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / s) '' T)
  have hblc : normalizedBlowupChart R T s = Desingularization.LogRegularModels.normalization A₀ := rfl
  have hts : ∀ t ∈ T, t / s = laurentMonomial e (ex t - ex s) := by
    intro t ht
    have h1 := ConeMonomials.laurentMonomial_add e (ex t - ex s) (ex s)
    rw [sub_add_cancel] at h1
    conv_lhs => rw [(hex t ht).2, (hex s hs).2]
    rw [h1, mul_div_cancel_right₀ _ (ConeMonomials.laurentMonomial_ne_zero e _)]
  let U : Set K := {u | u ∈ A' ∧ Desingularization.LogRegularModels.IsUnitIn R u}
  have hU1 : (1 : K) ∈ U := ⟨A'.one_mem, ConeMonomials.isU_one R⟩
  have hUm : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U := fun a ha b hb => ⟨A'.mul_mem ha.1 hb.1, isUnitIn_mul ha.2 hb.2⟩
  have hUD : U ⊆ D := fun u hu => hA'D hu.1
  have hA₀ : ∀ x ∈ A₀, ∃ u ∈ U, u * x ∈ D := by
    refine exists_mul_mem_of_mem_adjoin hU1 hUm hUD fun g hg => ?_
    rcases hg with hg | ⟨t, ht, rfl⟩
    · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hRloc.2 g hg
      refine ⟨b, ⟨hb, hbu⟩, ?_⟩
      rw [mul_div_cancel₀ _ hbu.2.1]; exact hA'D ha
    · refine ⟨1, hU1, ?_⟩
      rw [one_mul]; show t / s ∈ D; rw [hts t ht]
      exact hmD _ (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q₁ (AddSubmonoid.subset_closure (Or.inr ⟨t, ht, rfl⟩)))
  have hBD : ∀ x ∈ normalizedBlowupChart R T s, ∃ u ∈ U, u * x ∈ D :=
    exists_mul_mem_of_mem_adjoin hU1 hUm hUD fun g hg => exists_mul_mem_of_isIntegral hB hDn U hU1 hUm hUD hA₀ hg
  have hRA₀ : (R : Set K) ⊆ A₀ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hA₀B : ∀ x ∈ A₀, x ∈ normalizedBlowupChart R T s := fun x hx =>
    Algebra.subset_adjoin (isIntegral_algebraMap (R := A₀) (x := (⟨x, hx⟩ : A₀)))
  have hBR' : ∀ x ∈ normalizedBlowupChart R T s, x ∈ R' := fun x hx => hR'loc.1 hx
  have hRR' : R ≤ R' := fun x hx => hBR' x (hA₀B x (hRA₀ hx))
  have hA'R' : A' ≤ R' := le_trans hRloc.1 hRR'
  have hQ₁A₀ : ∀ a ∈ Q₁, laurentMonomial e a ∈ A₀ := by
    intro a ha
    induction ha using AddSubmonoid.closure_induction with
    | mem a ha =>
      rcases ha with ha | ⟨t, ht, rfl⟩
      · have haQ : a ∈ Q := by rw [← hGq]; exact AddSubmonoid.subset_closure ha
        obtain ⟨hP, -⟩ := hLC.2.2.2.2.1
        exact hRA₀ (hRloc.1 (hP (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, haQ, rfl⟩)))))
      · rw [← hts t ht]; exact Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)
    | zero => rw [ConeMonomials.laurentMonomial_zero]; exact A₀.one_mem
    | add a b _ _ ha hb => rw [ConeMonomials.laurentMonomial_add]; exact A₀.mul_mem ha hb
  have hDR' : D ≤ R' := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with hx | ⟨a, ha, rfl⟩
    · exact hA'R' hx
    · obtain ⟨n, hn, hna⟩ := ha
      refine hBR' _ (Algebra.subset_adjoin ?_)
      refine IsIntegral.of_pow hn ?_
      rw [← ConeMonomials.laurentMonomial_nsmul]
      exact isIntegral_algebraMap (R := A₀) (x := (⟨_, hQ₁A₀ _ hna⟩ : A₀))
  intro x hx
  refine hasCoeffsIn_of_isLocalizationOf hR'loc ?_ hτ.1 x hx
  intro b hb
  obtain ⟨u, ⟨huA, huR⟩, hub⟩ := hBD b hb
  exact RescaledTaylorMaps.hasCoeffsIn_of_mul_eq R' (τ b) (τ u) (τ (u * b)) (fun n => hA'R' (hτA u huA n))
    (fun n => hDR' (hτD _ hub n)) (by rw [hτ.1]; exact isUnitIn_of_le hRR' huR) (by rw [← map_mul, mul_comm])

end IntegralUnitSeries
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
