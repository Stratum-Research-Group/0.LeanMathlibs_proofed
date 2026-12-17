import Desingularization.LogResolution.ContractionFlows.ClosedSubring
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma embedding_mem_imageAmbientField (x : Y.T.K') : Z.E.i (x : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact ⟨x, Y.T.le₂ x.2, rfl⟩

lemma coeffFieldEmbedding_of_flowHom_eq_C_add_C_mul_X (x c : Y.T.K')
    (hψ : W.ψ x = PowerSeries.C x + PowerSeries.C c * PowerSeries.X) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (c : P) * (Z.b₀ : Z.E.Q) := by
  set a' : Z.N₀ := ⟨_, embedding_mem_imageAmbientField Z x⟩
  set c' : Z.N₀ := ⟨_, embedding_mem_imageAmbientField Z c⟩
  have hbC : ∀ z : Z.N₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.C z : PowerSeries Z.N₀) := fun z => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C z
  have hbX : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.X : PowerSeries Z.N₀) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ()
  let fa : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a', hbC a'⟩
  let fc : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C (-c'), hbC (-c')⟩
  let fX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, hbX⟩
  let fcX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C (-c') * PowerSeries.X,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hbC _) hbX⟩
  let f : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
    ⟨PowerSeries.C a' + PowerSeries.C (-c') * PowerSeries.X,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (hbC _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hbC _) hbX)⟩
  have hκ : Z.κ x = Z.Z.ζ f := by
    refine Z.κ_eq x f fun m => ?_
    rw [hψ]
    rcases m with _ | _ | m
    · simp [f, a']
    · simp [f, c']
    · simp [f]
  rw [hκ, Z.Z.add fa fcX f rfl, Z.Z.mul fc fX fcX rfl, Z.Z.cst a' fa rfl, Z.Z.cst (-c') fc rfl,
    Z.b₀_eq fX rfl]
  simp [a', c', sub_eq_add_neg]

lemma coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C (x : Y.T.K') (hψ : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i (x : P) := by
  have := coeffFieldEmbedding_of_flowHom_eq_C_add_C_mul_X Z x 0 (by rw [hψ, map_zero, zero_mul, add_zero])
  rw [this]; simp

lemma coeffFieldEmbedding_slope : Z.κ W.lam = Z.E.i (W.lam : P) := coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z _ (W.apply_eq_C_of_mem_perfectSubfield _ W.lam_mem.1)

lemma eta_lastCoord_mem_coeffField : η (lastCoord t hj) ∈ Y.T.K' := by
  apply Y.T.B₀_le
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj (Fin.last j), by simp, rfl⟩

lemma coeffFieldEmbedding_lastCoord : Z.κ ⟨_, eta_lastCoord_mem_coeffField (Y := Y)⟩ =
    Z.E.i (η (lastCoord t hj)) - Z.E.i (W.lam : P) * (Z.b₀ : Z.E.Q) :=
  coeffFieldEmbedding_of_flowHom_eq_C_add_C_mul_X Z _ _ (W.mv _ rfl)

lemma coeffFieldEmbedding_eq_embedding_of_mem_baseSubfield (x : Y.T.K') (h : K) (hh : h ∈ baseSubfield k t j) (hx : (x : P) = η h) :
    Z.κ x = Z.E.i (x : P) := coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z x (W.apply_eq_C_of_base x h hh hx)

lemma forall_exists_pow_char_pow_eq_of_pow_char {F : Type*} [CommRing F] {S : Set F} (hperf : ∀ x ∈ S, ∃ y ∈ S, y ^ p = x) :
    ∀ (M : ℕ), ∀ x ∈ S, ∃ y ∈ S, y ^ p ^ M = x := by
  intro M
  induction M with
  | zero => intro x hx; exact ⟨x, hx, by simp⟩
  | succ M ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := ih x hx
    obtain ⟨z, hz, rfl⟩ := hperf y hy
    exact ⟨z, hz, by rw [← pow_mul, pow_succ']⟩

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.IsCompatibleSetting T)
include hT

lemma coeffFieldEmbedding_mem_coeffField (x : Y.T.K') : Z.κ x ∈ T.K' := by rw [hT.K']; exact ⟨x, rfl⟩

lemma coeffFieldEmbedding_mem_closedSubring (x : Y.T.K') : Z.κ x ∈ closedSubring T := mem_closedSubring_of_mem_coeffField T (coeffFieldEmbedding_mem_coeffField hT x)

lemma variableImage_mem_closedSubring : (Z.b₀ : Z.E.Q) ∈ closedSubring T := by
  have hlam : (W.lam : P) ≠ 0 := fun h => W.lam_mem.2 (Subtype.ext h)
  have hilam : Z.E.i (W.lam : P) ≠ 0 := fun h => hlam (by
    have := Z.E.iso (W.lam : P); rw [h, norm_zero] at this; exact norm_eq_zero.1 this.symm)
  have e : (Z.b₀ : Z.E.Q) =
      ((Z.E.i.comp η) (lastCoord t hj) - Z.κ ⟨_, eta_lastCoord_mem_coeffField (Y := Y)⟩) * (Z.κ W.lam)⁻¹ := by
    rw [coeffFieldEmbedding_lastCoord, coeffFieldEmbedding_slope]; simp only [AlgHom.comp_apply]; field_simp; ring
  rw [e]
  refine (closedSubring T).mul_mem ((closedSubring T).sub_mem (eta_mem_closedSubring T _) (coeffFieldEmbedding_mem_closedSubring hT _)) ?_
  rw [← map_inv₀]; exact coeffFieldEmbedding_mem_closedSubring hT _

lemma exists_pow_char_pow_eq_embedding_slope (M : ℕ) : ∃ y ∈ closedSubring T, y ^ p ^ M = Z.E.i (W.lam : P) := by
  obtain ⟨y, hy, hyx⟩ := forall_exists_pow_char_pow_eq_of_pow_char (p := p) (S := (Y.T.P₀ : Set P)) Y.T.P₀_perf M _ W.lam_mem.1
  refine ⟨Z.E.i y, ?_, by rw [← map_pow, hyx]⟩
  have := coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z ⟨y, Y.T.le₁ hy⟩ (W.apply_eq_C_of_mem_perfectSubfield _ hy)
  rw [← this]; exact coeffFieldEmbedding_mem_closedSubring hT _

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
