import Desingularization.SemistableReduction.WeightedGaussCompletion.ConstantField
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_le_of_norm_sub_lt {x y : F} (h : ‖x - y‖ < ‖x‖) : ‖x‖ ≤ ‖y‖ := by
  have := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel] at this
  rcases le_max_iff.mp this with h1 | h1
  · linarith
  · exact h1

lemma norm_le_norm_sum_mul_of_approx {r : ℕ} (w : Fin r → F) (hw : ∀ b, ‖w b‖ ≤ 1) (D : Set F)
    (hD : ∀ c : Fin r → F, (∀ b, c b ∈ D) → ∀ s, ‖c s‖ ≤ ‖∑ b, c b * w b‖) (S : Set F)
    {c : Fin r → F} (hc : ∀ b, c b ∈ S)
    (happ : ∀ x ∈ S, ∀ (ε : ℝ), 0 < ε → ∃ d ∈ D, ‖x - d‖ < ε) (s : Fin r) :
    ‖c s‖ ≤ ‖∑ b, c b * w b‖ := by
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < ‖c s‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  choose d hdD hd using fun b => happ (c b) (hc b) (‖c s‖ / 2) (by positivity)
  have h1 : ‖c s‖ ≤ ‖d s‖ := norm_le_of_norm_sub_lt (by linarith [hd s])
  have h2 : ‖∑ b, (d b - c b) * w b‖ ≤ ‖c s‖ / 2 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => ?_
    rw [norm_mul, norm_sub_rev]
    calc ‖c b - d b‖ * ‖w b‖ ≤ ‖c b - d b‖ * 1 := by gcongr; exact hw b
      _ ≤ ‖c s‖ / 2 := by rw [mul_one]; exact (hd b).le
  have h3 : ‖∑ b, d b * w b‖ < ‖c s‖ := by
    have e : ∑ b, d b * w b = ∑ b, c b * w b + ∑ b, (d b - c b) * w b := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hlt ?_)
    linarith
  have := hD d hdD s
  linarith
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

def refl (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : AffinoidFrames.BigIsometricExtension k P :=
  { Q := P, big := hbig, i := AlgHom.id k P, iso := fun _ => rfl }

lemma map_refl_embedding (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {σ : Type} (g : MvPowerSeries σ P) :
    map ((refl hbig).i : P →+* (refl hbig).Q) g = g := by
  ext I; rfl

lemma norm_sum_substHom_mul_taylorEmbedding_eq {r : ℕ} (f : Fin r → G'.O) (y : Fin r → T.KK) :
    ‖∑ b, substHom T G G' (f b) * taylorEmbedding T G (y b)‖ =
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, subst T.st (f b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * T.taylor (y b)) := by
  have hb : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst T.st (f b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * T.taylor (y b)) := fun b =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBounded_subst (constantCoeff_toDisc T) (norm_coeff_toDisc_le_one T) ((G'.O_eq _).1 (f b).2)) ⟨‖y b‖, T.norm_coeff_taylor_le (y b)⟩
  have hS : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ b, subst T.st (f b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * T.taylor (y b)) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => hb b
  have hmem : renameSumEmpty n (∑ b, subst T.st (f b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * T.taylor (y b)) ∈ G.O :=
    (G.O_eq _).2 (isBounded_renameSumEmpty hS)
  have e : ∑ b, substHom T G G' (f b) * taylorEmbedding T G (y b) = G.ψ ⟨_, hmem⟩ := by
    simp_rw [substHom_apply, taylorEmbedding_apply, ← map_mul, ← map_sum]
    congr 1
    apply Subtype.ext
    simp [map_sum, map_mul]
  rw [e, G.iso]
  exact supNorm_renameSumEmpty hS

lemma norm_substHom_le_norm_sum_mul_taylorEmbedding (hO : T.OrthonormalPreserved) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {r : ℕ} (y : Fin r → T.KK)
    (hy : ∀ s, (y s : P) ∈ T.adjoinClosure ∧ ‖y s‖ ≤ 1)
    (hyo : ∀ c : Fin r → P, (∀ s, c s ∈ T.K') → ∀ s, ‖c s‖ ≤ ‖∑ b, c b * y b‖)
    (f : Fin r → G'.O) (s : Fin r) :
    ‖substHom T G G' (f s)‖ ≤ ‖∑ b, substHom T G G' (f b) * taylorEmbedding T G (y b)‖ := by
  have h := hO r y hy hyo (refl hbig) (fun b => (f b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun b => (G'.O_eq _).1 (f b).2) s
  simp only [map_refl_embedding] at h
  rw [norm_substHom, G'.iso, norm_sum_substHom_mul_taylorEmbedding_eq]
  exact h
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma exists_quotient_substHom_close (x : G.E) (hx : x ∈ extensionHomRange T G G') (ε : ℝ) (hε : 0 < ε) :
    ∃ d ∈ {x : G.E | ∃ a b : G'.O, x = substHom T G G' a / substHom T G G' b}, ‖x - d‖ < ε := by
  obtain ⟨e, rfl⟩ := hx
  obtain ⟨a, b, hab⟩ := G'.dense e ε hε
  refine ⟨substHom T G G' a / substHom T G G' b, ⟨a, b, rfl⟩, ?_⟩
  rw [← extensionHom_apply_psi, ← extensionHom_apply_psi, ← map_div₀, ← map_sub, norm_extensionHom]
  exact hab

theorem norm_le_norm_sum_mul_taylorEmbedding (hO : T.OrthonormalPreserved) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {r : ℕ} (y : Fin r → T.KK)
    (hy : ∀ s, (y s : P) ∈ T.adjoinClosure ∧ ‖y s‖ ≤ 1)
    (hyo : ∀ c : Fin r → P, (∀ s, c s ∈ T.K') → ∀ s, ‖c s‖ ≤ ‖∑ b, c b * y b‖)
    (c : Fin r → G.E) (hc : ∀ b, c b ∈ extensionHomRange T G G') (s : Fin r) :
    ‖c s‖ ≤ ‖∑ b, c b * taylorEmbedding T G (y b)‖ := by
  classical
  refine norm_le_norm_sum_mul_of_approx (fun b => taylorEmbedding T G (y b)) (fun b => by rw [norm_taylorEmbedding]; exact (hy b).2)
    {x : G.E | ∃ a b : G'.O, x = substHom T G G' a / substHom T G G' b} ?_ (extensionHomRange T G G') hc
    (exists_quotient_substHom_close T G G') s
  intro c hcD s
  choose a d had using hcD
  let a' : Fin r → G'.O := fun b => if substHom T G G' (d b) = 0 then 0 else a b
  let d' : Fin r → G'.O := fun b => if substHom T G G' (d b) = 0 then 1 else d b
  have hd' : ∀ b, substHom T G G' (d' b) ≠ 0 := fun b => by
    simp only [d']; split_ifs with h
    · simp
    · exact h
  have hc' : ∀ b, c b = substHom T G G' (a' b) / substHom T G G' (d' b) := fun b => by
    simp only [a', d']; split_ifs with h
    · rw [had b, h]; simp
    · exact had b
  set Dn := ∏ b, substHom T G G' (d' b) with hDn
  have hDn0 : Dn ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hd' b
  let g : Fin r → G'.O := fun b => a' b * ∏ b' ∈ Finset.univ.erase b, d' b'
  have hg : ∀ b, substHom T G G' (g b) = c b * Dn := fun b => by
    simp only [g, map_mul, map_prod]
    rw [hc' b, hDn, ← Finset.mul_prod_erase Finset.univ (fun b => substHom T G G' (d' b))
      (Finset.mem_univ b)]
    field_simp [hd' b]
  have key := norm_substHom_le_norm_sum_mul_taylorEmbedding T G G' hO hbig y hy hyo g s
  simp_rw [hg] at key
  have e : ∑ b, c b * Dn * taylorEmbedding T G (y b) = Dn * ∑ b, c b * taylorEmbedding T G (y b) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, norm_mul, norm_mul, mul_comm] at key
  exact le_of_mul_le_mul_left key (norm_pos_iff.mpr hDn0)
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
