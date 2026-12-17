import Desingularization.LogResolution.OrthonormalFrames.PowerDecomposition
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.PowerDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_natCast_le_one (a : ℕ) : ‖(a : P)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one.1 inferInstance) a

lemma hasBoundedCoeffs_hasseDeriv (K : σ →₀ ℕ) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv K f) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨C0, fun L => ?_⟩
  rw [coeff_hasseDeriv_eq_prod_choose_mul, norm_mul, norm_prod]
  have h1 : ∏ s, ‖(((L s + K s).choose (K s) : ℕ) : P)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => norm_natCast_le_one _
  calc _ ≤ 1 * ‖coeff (L + K) f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ C0 := by rw [one_mul]; exact hC _

lemma hasBoundedCoeffs_monomial_one (J : σ →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (monomial J (1 : P)) :=
  ⟨1, fun L => by rw [coeff_monomial]; split_ifs <;> simp⟩

lemma hasBoundedCoeffs_powerDecompComponent (rt : P → P) (q : ℕ) (hq : 0 < q) (hrt : ∀ x, rt x ^ q = x) {f : MvPowerSeries σ P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : σ → Fin q) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (powerDecompComponent rt q f I) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨max 1 C0, fun J => ?_⟩
  rw [coeff_powerDecompComponent]
  set x := rt (coeff (exponentOfFin I + q • J) f)
  by_cases h1 : ‖x‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push_neg at h1
    have : ‖x‖ ≤ ‖x‖ ^ q := by
      calc ‖x‖ = ‖x‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖x‖ ^ q := pow_le_pow_right₀ h1.le hq
    rw [← norm_pow, hrt] at this
    exact this.trans ((hC _).trans (le_max_right _ _))

lemma monomial_one_eq_prod_X_pow {R : Type u} [CommRing R] (J : σ →₀ ℕ) :
    monomial J (1 : R) = ∏ m, (X m : MvPowerSeries σ R) ^ J m := by
  simp_rw [X_pow_eq]
  rw [prod_monomial, Finset.prod_const_one, Finsupp.univ_sum_single]

end

section
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
variable {n : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] [CharP Q p]

theorem coeff_taylor_eq_hasseDeriv (hac : ∀ (N : ℕ) (x : P), ∃ y : P, y ^ p ^ N = x)
    (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ξ : O →+* Q) (iP : P →+* Q)
    (hξC : ∀ c, ξ (algebraMap P O c) = iP c)
    (KK : Subfield Q) (hle : ∀ f, ξ f ∈ KK) (T : KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)
    (hTc : ∀ x, constantCoeff (T x) = x)
    (hTX : ∀ m, T ⟨ξ ⟨X m, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩, hle _⟩ = C (ξ ⟨X m, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩) + X m)
    (f : O) (K : Fin n →₀ ℕ) :
    coeff K (T ⟨ξ f, hle f⟩) = ξ ⟨hasseDeriv K f, (hO _).2 (hasBoundedCoeffs_hasseDeriv K ((hO _).1 f.2))⟩ := by
  classical
  set N := K.degree + 1
  have hK : ∀ m, K m < p ^ N := fun m => Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.lt_pow_degree_succ (p := p) K m
  choose rt hrt using hac N
  have hq : 0 < p ^ N := pow_pos hp.out.pos N
  have hf := (hO _).1 f.2
  let g : (Fin n → Fin (p ^ N)) → O := fun I => ⟨powerDecompComponent rt (p ^ N) f I, (hO _).2 (hasBoundedCoeffs_powerDecompComponent rt _ hq hrt hf I)⟩
  let mo : (Fin n →₀ ℕ) → O := fun J => ⟨monomial J 1, (hO _).2 (hasBoundedCoeffs_monomial_one J)⟩
  let Xo : Fin n → O := fun m => ⟨X m, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩
  have hmo : ∀ J, mo J = ∏ m, Xo m ^ J m := fun J => Subtype.ext (by
    simp only [mo, Xo, monomial_one_eq_prod_X_pow, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow])
  have hdec : f = ∑ I, mo (exponentOfFin I) * g I ^ p ^ N := Subtype.ext (by
    simp only [mo, g, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
    exact eq_sum_monomial_mul_powerDecompComponent_pow rt N hrt (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))
  have hhas : (⟨hasseDeriv K f, (hO _).2 (hasBoundedCoeffs_hasseDeriv K hf)⟩ : O) = ∑ I, algebraMap P O
      (∏ m, (((I m : ℕ).choose (K m) : ℕ) : P)) * (mo (exponentOfFin I - K) * g I ^ p ^ N) := Subtype.ext (by
    simp only [mo, g, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
      Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
    exact hasseDeriv_eq_sum_powerDecompComponent rt N hrt (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) K hK)
  let ε : Fin n → KK := fun m => ⟨ξ (Xo m), hle _⟩
  have hKK : (⟨ξ f, hle f⟩ : KK) = ∑ I : Fin n → Fin (p ^ N),
      (∏ m, ε m ^ (I m : ℕ)) * (⟨ξ (g I), hle _⟩ : KK) ^ p ^ N := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow, ε]
    conv_lhs => rw [hdec]
    simp only [map_sum, map_mul, map_pow, hmo, map_prod, exponentOfFin_apply]
  rw [hKK, hhas, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul, map_pow, map_prod, Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.coeff_mul_pow_char_pow N _ _ K hK, hTc]
  have hTX' : ∀ m, T ⟨ξ (Xo m), hle _⟩ = C (ξ (Xo m)) + X m := fun m => hTX m
  simp only [map_pow, ε, hTX']
  rw [coeff_prod_C_add_X_pow, map_mul, map_mul, map_pow, hξC, hmo, map_prod, map_prod]
  simp only [map_natCast, map_pow, Finsupp.tsub_apply, exponentOfFin_apply]
  rw [Finset.prod_mul_distrib]
  ring

end

section
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma hasBoundedCoeffs_seriesMap (S : TangentModelData p ι t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ h) := ⟨_, S.vc.contr h⟩

lemma pointEmbedding_mem_completedFirstVarsField (h : S₀.M) : L.η h ∈ L.KKj := by
  have := L.O_le ⟨S₀.Φ h, (L.O_eq _).2 (hasBoundedCoeffs_seriesMap S₀ h)⟩
  rwa [L.ξ_L h _ rfl] at this

theorem flagTaylor_pointEmbedding_eq_seriesMap [hp : Fact p.Prime] [CharP k p] (hac : IsAlgClosed P) (Y : TaylorData L) (h : S₀.M)
    (h' : Y.S.M) (hh' : (h' : K) = h) : Y.tayj ⟨L.η h, pointEmbedding_mem_completedFirstVarsField h⟩ = Y.S.Φ h' := by
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hac' : ∀ (N : ℕ) (x : P), ∃ y : P, y ^ p ^ N = x := fun N x =>
    IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos N)
  have hTX : ∀ m, Y.tayj ⟨L.ξ ⟨X m, (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩, L.O_le _⟩ =
      C (L.ξ ⟨X m, (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩) + X m := by
    intro m
    have e : (⟨L.ξ ⟨X m, (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩, L.O_le _⟩ : L.KKj) = L.εj m :=
      Subtype.ext (L.εj_eq m _ rfl).symm
    rw [e, Y.tayj_ε]
    exact congrArg (fun x => C x + X m) (L.εj_eq m _ rfl)
  let f : L.O := ⟨S₀.Φ h, (L.O_eq _).2 (hasBoundedCoeffs_seriesMap S₀ h)⟩
  have e1 : (⟨L.η h, pointEmbedding_mem_completedFirstVarsField h⟩ : L.KKj) = ⟨L.ξ f, L.O_le f⟩ := Subtype.ext (L.ξ_L h f rfl).symm
  ext I
  rw [e1, coeff_taylor_eq_hasseDeriv hac' L.O L.O_eq L.ξ (E.i : P →+* E.Q) L.ξ_C L.KKj L.O_le Y.tayj Y.tayj_c hTX f I]
  exact (Y.Φ_eq h h' I _ hh' rfl).symm

end

end Desingularization.LogResolution.DeckTransformations.PowerDecomposition
