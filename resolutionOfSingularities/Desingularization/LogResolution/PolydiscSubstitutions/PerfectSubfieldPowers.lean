import Desingularization.LogResolution.PolydiscSubstitutions.BaseSeriesAtStart
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {R S : Type u} [CommRing R] [CommRing S] {σ : Type} {p : ℕ} [Fact p.Prime] [CharP S p]

theorem map_eq_C_of_constantCoeff_of_forall_exists_pow_pow_eq (φ : R →+* S) (T : R →+* MvPowerSeries σ S) (hc : ∀ x, constantCoeff (T x) = φ x)
    (y : R) (hy : ∀ N : ℕ, ∃ z, z ^ p ^ N = y) : T y = C (φ y) := by
  have hp := (Fact.out : p.Prime)
  have hinj : Function.Injective (algebraMap S (MvPowerSeries σ S)) := fun a b hab => by
    have := congrArg constantCoeff hab
    simpa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self] using this
  have : CharP (MvPowerSeries σ S) p := charP_of_injective_algebraMap hinj p
  rw [← sub_eq_zero]
  ext J
  rw [map_zero]
  obtain ⟨z, rfl⟩ := hy J.degree
  have e : T (z ^ p ^ J.degree) - C (φ (z ^ p ^ J.degree)) = (T z - C (φ z)) ^ p ^ J.degree := by
    simp only [map_pow, sub_pow_char_pow]
  rw [e]
  apply coeff_of_lt_order
  refine lt_of_lt_of_le ?_ (le_order_pow_of_constantCoeff_eq_zero _ (by rw [map_sub, hc, constantCoeff_C, sub_self]))
  exact_mod_cast Nat.lt_pow_self hp.one_lt

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y}

lemma coeffFieldEmbedding_eq_of_eq_lastCoord (Z : FlowStartData W) (c : Y.T.K') (hc : (c : P) = η (lastCoord t hj)) :
    Z.κ c = Z.E.i (c : P) - Z.E.i (W.lam : P) * (Z.b₀ : Z.E.Q) := by
  have ha : Z.E.i (c : P) ∈ Z.N₀ := embedding_mem_imageAmbientField Z ⟨c, Y.T.le₂ c.2⟩
  have hl : -Z.E.i (W.lam : P) ∈ Z.N₀ := Z.N₀.neg_mem (embedding_mem_imageAmbientField Z ⟨W.lam, Y.T.le₂ W.lam.2⟩)
  let a : Z.N₀ := ⟨_, ha⟩
  let b : Z.N₀ := ⟨_, hl⟩
  let fa : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fb : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C b, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _⟩
  let fbX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C b * PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul fb.2 fX.2⟩
  let f : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a + PowerSeries.C b * PowerSeries.X,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add fa.2 fbX.2⟩
  have h1 := Z.κ_eq c f (fun m => by
    rw [W.mv c hc]
    rcases m with _ | _ | m
    · simp [f, a]
    · simp [f, b, PowerSeries.coeff_C]
    · simp [f])
  rw [h1, Z.Z.add fa fbX f rfl, Z.Z.mul fb fX fbX rfl, Z.Z.cst a fa rfl, Z.Z.cst b fb rfl, Z.b₀_eq fX rfl]
  simp [a, b, sub_eq_add_neg]

lemma exists_mem_perfectSubfield_pow_pow_eq (Y' : UltrametricSetting p η n 0 (j + 1)) {l : P} (hl : l ∈ Y'.P₀) :
    ∀ N : ℕ, ∃ z ∈ Y'.P₀, z ^ p ^ N = l := by
  intro N
  induction N with
  | zero => exact ⟨l, hl, by simp⟩
  | succ N ih =>
    obtain ⟨z, hz, hzN⟩ := ih
    obtain ⟨y, hy, hyp⟩ := Y'.P₀_perf z hz
    exact ⟨y, hy, by rw [pow_succ', pow_mul, hyp, hzN]⟩

theorem taylor_sub_C_eq_of_eq_coeffFieldEmbedding [Fact p.Prime] [CharP k p] (Z : FlowStartData W) (x : Z.N) (c : Y.T.K')
    (hc : (c : P) = η (lastCoord t hj)) (hx : (x : Z.E.Q) = Z.κ c) :
    Z.taylor x - C (x : Z.E.Q) =
      renameSumFinZeroFinOne (map (Z.E.i : P →+* Z.E.Q) (Y.T.taylor ⟨η (lastCoord t hj), Y.T.L_le _⟩)) - C (Z.E.i (η (lastCoord t hj))) -
        C (Z.E.i (W.lam : P)) * X (Sum.inr 0) := by
  have : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  have hcN : Z.E.i (c : P) ∈ Z.N := imageAmbientField_le_ambientField Z (embedding_mem_imageAmbientField Z ⟨c, Y.T.le₂ c.2⟩)
  have hlN : Z.E.i (W.lam : P) ∈ Z.N := imageAmbientField_le_ambientField Z (embedding_mem_imageAmbientField Z ⟨W.lam, Y.T.le₂ W.lam.2⟩)
  have hxe : x = ⟨_, hcN⟩ - ⟨_, hlN⟩ * Z.b₀ := Subtype.ext (by
    rw [hx, coeffFieldEmbedding_eq_of_eq_lastCoord Z c hc]; simp)
  have hl : Z.taylor ⟨_, hlN⟩ = C (Z.E.i (W.lam : P)) := by
    refine map_eq_C_of_constantCoeff_of_forall_exists_pow_pow_eq (p := p) Z.N.subtype Z.taylor Z.constantCoeff_taylor ⟨_, hlN⟩ (fun N => ?_)
    obtain ⟨z, hz, hzN⟩ := exists_mem_perfectSubfield_pow_pow_eq Y.T.toUltrametricSetting W.lam_mem.1 N
    refine ⟨⟨Z.E.i z, imageAmbientField_le_ambientField Z (embedding_mem_imageAmbientField Z ⟨z, Y.T.le₂ (Y.T.le₁ hz)⟩)⟩, Subtype.ext ?_⟩
    simp [← map_pow, hzN]
  have hb : Z.taylor Z.b₀ = C (Z.b₀ : Z.E.Q) + X (Sum.inr 0) := by
    have h := Z.taylor_ambientCoords (.inr 0); rw [Z.ε_eq.2 0] at h; exact h
  have hcT : Z.taylor ⟨_, hcN⟩ = renameSumFinZeroFinOne (map (Z.E.i : P →+* Z.E.Q) (Y.T.taylor ⟨η (lastCoord t hj), Y.T.L_le _⟩)) :=
    Z.tay₀ ⟨η (lastCoord t hj), Y.T.L_le _⟩ ⟨_, hcN⟩ (by simp [hc])
  subst hxe
  rw [map_sub, map_mul, hl, hb, hcT]
  simp only [Subfield.coe_sub, Subfield.coe_mul, map_sub, map_mul]
  rw [hc]
  ring

end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
