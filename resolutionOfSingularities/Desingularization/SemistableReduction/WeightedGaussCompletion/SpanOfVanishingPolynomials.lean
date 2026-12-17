import Desingularization.SemistableReduction.WeightedGaussCompletion.TotalDegreeOfSpan
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (F : AffinoidFrames.OrthonormalFlagFrame T) (Δ : AffinoidFrames.FramedDatum F) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))

include hte in
theorem mem_span_of_totalDegree_le_of_eval₂_eq_zero (hO : T.OrthonormalPreserved) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hBA : AlgClosedValuedFields.ExistsBestApproximation.{u})
    (G₁ : MvPolynomial (Fin Δ.Fr.m) (extensionHomRange T G G')) (hdeg : G₁.totalDegree ≤ F.N)
    (hev : MvPolynomial.eval₂ (extensionHomRange T G G').subtype (thetaGen T F Δ G) G₁ = 0) :
    G₁ ∈ Submodule.span (extensionHomRange T G G') (MvPolynomial.map (thetaCoeffField T G G' tay' htl) '' Δ.Fr.I) := by
  classical
  set A := (setOf_sum_le_finite Δ.Fr.m F.N).toFinset with hA
  set e := A.equivFin
  let α : Fin A.card → (Fin Δ.Fr.m →₀ ℕ) := fun i => (e.symm i).1
  have hαA : ∀ i, α i ∈ A := fun i => (e.symm i).2
  have hαdeg : ∀ i, ((α i).sum fun _ e => e) ≤ F.N := fun i => by
    have := hαA i; rw [hA, Set.Finite.mem_toFinset] at this; exact this
  let mon0 : (Fin Δ.Fr.m →₀ ℕ) → T.KK := fun β => MvPolynomial.eval₂ (coeffFieldInclusion T) (genAmbient T F Δ) (MvPolynomial.monomial β 1)
  let v : Fin A.card → P := fun i => (mon0 (α i) : P)
  have hv : ∀ i, v i ∈ adjoinImageSubring T := fun i => by
    simp only [v, mon0]
    rw [coe_eval₂_coeffFieldInclusion]
    exact eval₂_mem_subring _ _ _ (fun r => mem_adjoinImageSubring_of_mem_coeffField T r.2) (fun l => eta_mem_adjoinImageSubring T _) _
  have honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ T.K', ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := T.P₀_onto r hr; exact ⟨x, T.le₁ hx, hxr⟩
  obtain ⟨r, y, hyS, hyo, hyexp, hyspan⟩ := exists_orthonormal_spanning_family T.K' hBA T.sph honto (adjoinImageSubring T)
    (fun x hx => mem_adjoinImageSubring_of_mem_coeffField T hx) A.card v hv
  choose a haK ha using hyexp
  choose ec hecK hec using hyspan
  let yK : Fin r → T.KK := fun b => ⟨y b, mem_ambientField_of_mem_adjoinImageSubring T (hyS b).1⟩
  let aK : Fin A.card → Fin r → T.K' := fun i b => ⟨a i b, haK i b⟩
  let eK : Fin r → Fin A.card → T.K' := fun b i => ⟨ec b i, hecK b i⟩
  let Q : Fin r → MvPolynomial (Fin Δ.Fr.m) T.K' := fun b => ∑ i, MvPolynomial.monomial (α i) (eK b i)
  let R : Fin A.card → MvPolynomial (Fin Δ.Fr.m) T.K' := fun i =>
    MvPolynomial.monomial (α i) 1 - ∑ b, MvPolynomial.C (aK i b) * Q b
  have hmon : ∀ (β : Fin Δ.Fr.m →₀ ℕ) (c : T.K'),
      MvPolynomial.eval₂ (coeffFieldInclusion T) (genAmbient T F Δ) (MvPolynomial.monomial β c) = coeffFieldInclusion T c * mon0 β := by
    intro β c; simp [mon0, MvPolynomial.eval₂_monomial]
  have hmon0 : ∀ i, mon0 (α i) = ∑ b, coeffFieldInclusion T (aK i b) * yK b := fun i => by
    apply Subtype.ext
    push_cast
    exact ha i
  have hQev : ∀ b, MvPolynomial.eval₂ (coeffFieldInclusion T) (genAmbient T F Δ) (Q b) = yK b := fun b => by
    simp only [Q, MvPolynomial.eval₂_sum, hmon]
    apply Subtype.ext
    push_cast
    change _ = y b
    rw [hec b]
    rfl
  have hRev : ∀ i, MvPolynomial.eval₂ (coeffFieldInclusion T) (genAmbient T F Δ) (R i) = 0 := fun i => by
    simp only [R, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, hQev]
    rw [hmon, map_one, one_mul, hmon0, sub_self]
  have hmdeg : ∀ i (c : T.K'), (MvPolynomial.monomial (α i) c).totalDegree ≤ F.N := fun i c =>
    (MvPolynomial.totalDegree_monomial_le _ _).trans (hαdeg i)
  have hQdeg : ∀ b, (Q b).totalDegree ≤ F.N := fun b => totalDegree_sum_le _ _ fun i _ => hmdeg i _
  have hRdeg : ∀ i, (R i).totalDegree ≤ F.N := fun i => by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (hmdeg i 1) ?_)
    refine totalDegree_sum_le _ _ fun b _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans (hQdeg b)
  have hRspan : ∀ i, R i ∈ Submodule.span T.K' Δ.Fr.I := fun i => by
    refine (Δ.I_eq (R i)).2 ⟨hRdeg i, ?_⟩
    rw [← coe_eval₂_genAmbient T F Δ, hRev i]; rfl
  have hsupp : G₁.support ⊆ A := fun s hs => by
    rw [hA, Set.Finite.mem_toFinset]
    exact (MvPolynomial.le_totalDegree hs).trans hdeg
  have hG₁ : G₁ = ∑ i, MvPolynomial.monomial (α i) (G₁.coeff (α i)) := by
    conv_lhs => rw [MvPolynomial.as_sum G₁]
    rw [Finset.sum_subset hsupp (fun s _ hs => by
      rw [MvPolynomial.notMem_support_iff.mp hs, map_zero])]
    exact sum_eq_sum_equivFin_symm A _
  set g : Fin A.card → extensionHomRange T G G' := fun i => G₁.coeff (α i) with hg
  let D : Fin r → extensionHomRange T G G' := fun b => ∑ i, g i * thetaCoeffField T G G' tay' htl (aK i b)
  have hev1 : ∀ (β : Fin Δ.Fr.m →₀ ℕ) (c : extensionHomRange T G G'), MvPolynomial.eval₂ (extensionHomRange T G G').subtype
      (thetaGen T F Δ G) (MvPolynomial.monomial β c) = (c : G.E) * taylorEmbedding T G (mon0 β) := by
    intro β c
    rw [MvPolynomial.eval₂_monomial]
    simp only [mon0, MvPolynomial.eval₂_monomial, map_one, one_mul, thetaGen, Finsupp.prod, map_prod,
      map_pow]
    rfl
  have hevD : MvPolynomial.eval₂ (extensionHomRange T G G').subtype (thetaGen T F Δ G) G₁ =
      ∑ b, (D b : G.E) * taylorEmbedding T G (yK b) := by
    rw [hG₁, MvPolynomial.eval₂_sum]
    simp only [hev1, hmon0, map_sum, map_mul, Finset.mul_sum, D]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ((thetaCoeffField T G G' tay' htl (aK i b) : extensionHomRange T G G') : G.E) = taylorEmbedding T G (coeffFieldInclusion T (aK i b)) from
      coe_thetaCoeffField T G G' tay' htl hte _]
    simp only [hg]
    ring
  have hD : ∀ b, D b = 0 := fun b => by
    have := norm_le_norm_sum_mul_taylorEmbedding T G G' hO hbig yK (fun s => ⟨mem_adjoinClosure_of_mem_adjoinImageSubring T (hyS s).1, (hyS s).2.le⟩)
      hyo (fun b => (D b : G.E)) (fun b => (D b).2) b
    rw [← hevD, hev, norm_zero] at this
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))
  have hid : G₁ = ∑ i, g i • MvPolynomial.map (thetaCoeffField T G G' tay' htl) (R i) +
      ∑ b, D b • MvPolynomial.map (thetaCoeffField T G G' tay' htl) (Q b) := by
    simp only [R, map_sub, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_monomial, map_one,
      smul_sub, Finset.smul_sum]
    have e1 : ∀ i b, g i • (MvPolynomial.C (thetaCoeffField T G G' tay' htl (aK i b)) *
        MvPolynomial.map (thetaCoeffField T G G' tay' htl) (Q b)) =
        (g i * thetaCoeffField T G G' tay' htl (aK i b)) • MvPolynomial.map (thetaCoeffField T G G' tay' htl) (Q b) := by
      intro i b
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← MvPolynomial.C_mul]
    simp only [e1, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun i b => _), ← hG₁]
    simp only [D, Finset.sum_smul]
    abel
  rw [hid]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (map_mem_span_image_map _ _ _ (hRspan i))) (Submodule.sum_mem _ fun b _ => ?_)
  rw [hD b, zero_smul]
  exact Submodule.zero_mem _
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
