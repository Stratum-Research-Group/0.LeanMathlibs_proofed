import Desingularization.SemistableReduction.PthRootSeries.ClosureSubring
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma embedding_coe_mem_coeffField (x : Y.T.K') : Z.E.i (x : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact ⟨x, Y.T.le₂ x.2, rfl⟩

lemma coeffEmbedding_eq_sub_of_flowHom_eq (x c : Y.T.K')
    (hψ : W.ψ x = PowerSeries.C x + PowerSeries.C c * PowerSeries.X) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (c : P) * (Z.b₀ : Z.E.Q) := by
  set a' : Z.N₀ := ⟨_, embedding_coe_mem_coeffField Z x⟩
  set c' : Z.N₀ := ⟨_, embedding_coe_mem_coeffField Z c⟩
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

lemma coeffEmbedding_eq_of_flowHom_eq_C (x : Y.T.K') (hψ : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i (x : P) := by
  have := coeffEmbedding_eq_sub_of_flowHom_eq Z x 0 (by rw [hψ, map_zero, zero_mul, add_zero])
  rw [this]; simp

lemma coeffEmbedding_slope : Z.κ W.lam = Z.E.i (W.lam : P) := coeffEmbedding_eq_of_flowHom_eq_C Z _ (W.apply_perfect_eq_C _ W.lam_mem.1)

lemma eta_lastInitialCoord_mem_coeffField : η (lastInitialCoord t hj) ∈ Y.T.K' := by
  apply Y.T.B₀_le
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj (Fin.last j), by simp, rfl⟩

lemma coeffEmbedding_lastInitialCoord : Z.κ ⟨_, eta_lastInitialCoord_mem_coeffField (Y := Y)⟩ =
    Z.E.i (η (lastInitialCoord t hj)) - Z.E.i (W.lam : P) * (Z.b₀ : Z.E.Q) :=
  coeffEmbedding_eq_sub_of_flowHom_eq Z _ _ (W.mv _ rfl)

lemma coeffEmbedding_eq_of_mem_adjoinInitial (x : Y.T.K') (h : K) (hh : h ∈ adjoinInitial k t j) (hx : (x : P) = η h) :
    Z.κ x = Z.E.i (x : P) := coeffEmbedding_eq_of_flowHom_eq_C Z x (W.apply_base_eq_C x h hh hx)

lemma exists_pow_char_pow_eq_of_forall_exists_pow_char_eq {F : Type*} [CommRing F] {S : Set F} (hperf : ∀ x ∈ S, ∃ y ∈ S, y ^ p = x) :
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
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.IsTangentSettingAt T)
include hT

lemma coeffEmbedding_mem_coeffField (x : Y.T.K') : Z.κ x ∈ T.K' := by rw [hT.K']; exact ⟨x, rfl⟩

lemma coeffEmbedding_mem_closureSubring (x : Y.T.K') : Z.κ x ∈ closureSubring T := mem_closureSubring_of_mem_coeffField T (coeffEmbedding_mem_coeffField hT x)

lemma variableValue_mem_closureSubring : (Z.b₀ : Z.E.Q) ∈ closureSubring T := by
  have hlam : (W.lam : P) ≠ 0 := fun h => W.lam_mem.2 (Subtype.ext h)
  have hilam : Z.E.i (W.lam : P) ≠ 0 := fun h => hlam (by
    have := Z.E.iso (W.lam : P); rw [h, norm_zero] at this; exact norm_eq_zero.1 this.symm)
  have e : (Z.b₀ : Z.E.Q) =
      ((Z.E.i.comp η) (lastInitialCoord t hj) - Z.κ ⟨_, eta_lastInitialCoord_mem_coeffField (Y := Y)⟩) * (Z.κ W.lam)⁻¹ := by
    rw [coeffEmbedding_lastInitialCoord, coeffEmbedding_slope]; simp only [AlgHom.comp_apply]; field_simp; ring
  rw [e]
  refine (closureSubring T).mul_mem ((closureSubring T).sub_mem (eta_mem_closureSubring T _) (coeffEmbedding_mem_closureSubring hT _)) ?_
  rw [← map_inv₀]; exact coeffEmbedding_mem_closureSubring hT _

lemma exists_pow_char_pow_eq_embedding_slope (M : ℕ) : ∃ y ∈ closureSubring T, y ^ p ^ M = Z.E.i (W.lam : P) := by
  obtain ⟨y, hy, hyx⟩ := exists_pow_char_pow_eq_of_forall_exists_pow_char_eq (p := p) (S := (Y.T.P₀ : Set P)) Y.T.P₀_perf M _ W.lam_mem.1
  refine ⟨Z.E.i y, ?_, by rw [← map_pow, hyx]⟩
  have := coeffEmbedding_eq_of_flowHom_eq_C Z ⟨y, Y.T.le₁ hy⟩ (W.apply_perfect_eq_C _ hy)
  rw [← this]; exact coeffEmbedding_mem_closureSubring hT _

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
