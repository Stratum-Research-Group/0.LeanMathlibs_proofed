import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Submodule
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem toFun_pow (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simpa using w.one
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

theorem span_le_of_idealNorm_le (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {a b : IdealSheaf k K} (ha : IsCoherentIdeal F.X a)
    (hab : IsCoherentIdeal F.X (idealMul b F.π)) {w : LocalSeminorm k K} {R₀ R : Subalgebra k K} (h0 : R₀ ∈ F.X) (c0 : w.IsCentredAt R₀)
    (c : w.IsCentredAt R) (le : R₀ ≤ R) (hp : ∃ g, span R (a R₀) ⊔ span R (idealMul b F.π R₀) = span R {g})
    (hpos : 0 < idealNorm F.X (idealMul b F.π) w) (hn : idealNorm F.X a w ≤ idealNorm F.X (idealMul b F.π) w) :
    span R (a R₀) ≤ span R (idealMul b F.π R₀) := by
  obtain ⟨g, hg⟩ := hp
  obtain ⟨sa, -, ba⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP F.var ha h0 c0
  obtain ⟨sb, ⟨f, hf, ef⟩, bb⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP F.var hab h0 c0
  have hgm : g ∈ span R (a R₀ ∪ idealMul b F.π R₀) := by rw [span_union, hg]; exact mem_span_singleton_self g
  have hv := toFun_le_of_mem_span c (A := a R₀ ∪ idealMul b F.π R₀)
    (fun x hx => hx.elim (fun h => le (sa h)) (fun h => le (sb h))) hpos.le
    (fun x hx => hx.elim (fun h => (ba x h).trans hn) (fun h => bb x h)) g hgm
  have e := span_singleton_eq_of_toFun_le c hg hv.1 (mem_sup_right (subset_span hf)) (by rw [← ef]; exact hpos)
    (by rw [← ef]; exact hv.2)
  exact le_sup_left.trans (e.le.trans ((span_singleton_le_iff_mem _ _).2 (subset_span hf)))

theorem isSeenMonomiallyAt_both_of_span_eq_sup_mul_pow (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hIs : IdealSheafProperties k) (hP : ValuativePointProperties k) (hN : NormalizedBlowupProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {B B' a b r : IdealSheaf k K} {M : ℕ} (hBq : F.IsAdmissibleIdeal F.X B) (hB'i : IsCoherentIdeal F.X B')
    (hbq : F.IsAdmissibleIdeal F.X b) (hrq : F.IsAdmissibleIdeal F.X r) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) {R₀ R : Subalgebra k K} (h0 : R₀ ∈ F.X)
    (c0 : w.IsCentredAt R₀) (hR : R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus F B) (c : w.IsCentredAt R)
    (hpow : ∀ R ∈ F.X, idealPow (pullback F.X F.π) M R ⊆ B R)
    (hsm : span R (a R₀) ≤ span R (idealMul b F.π R₀)) (hpb : IsPrincipalAt (pullback F.X b) R)
    (er : ∀ S : Subalgebra k K, R₀ ≤ S →
      span S (r R₀) = span S (B R₀) * span S (b R₀) ^ M ⊔ span S (B' R₀) * span S (a R₀) ^ M)
    (hBb : IsCoherentIdeal F.X (idealMul B (idealPow b M)))
    (hPB : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F B B w) (hPBb : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F B (idealMul B (idealPow b M)) w) :
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F r B w ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F B r w := by
  have le0 := (below hP F.var hR.1 c h0 c0).1
  have hXo := isOpenSubspace_self F.var
  have h1 : span R (B' R₀) ≤ 1 := span_le.2 fun x hx =>
    mem_one.2 ⟨⟨x, le0 (ideal_subset hXo hB'i h0 hx)⟩, rfl⟩
  have h2 : span R (F.π R₀) ^ M ≤ span R (B R₀) := by
    have e := span_idealPow le0 (pullback F.X F.π) M
    rw [hIs.pull_self F.var F.idl h0] at e
    rw [← e]; exact span_mono (hpow R₀ h0)
  have h3 : span R (B' R₀) * span R (a R₀) ^ M ≤ span R (B R₀) * span R (b R₀) ^ M := by
    have hs : span R (a R₀) ≤ span R (b R₀) * span R (F.π R₀) := hsm.trans (span_idealMul le0 b F.π).le
    calc _ ≤ 1 * (span R (b R₀) * span R (F.π R₀)) ^ M := mul_le_mul' h1 (pow_le_pow_left' hs M)
      _ = span R (F.π R₀) ^ M * span R (b R₀) ^ M := by rw [one_mul, mul_pow, mul_comm]
      _ ≤ _ := mul_le_mul' h2 le_rfl
  have eB : ∀ S : Subalgebra k K, R₀ ≤ S →
      span S (idealMul B (idealPow b M) R₀) = span S (B R₀) * span S (b R₀) ^ M := fun S h => by
    rw [span_idealMul h, span_idealPow h]
  have er' : span R (r R₀) = span R (idealMul B (idealPow b M) R₀) := by
    rw [er R le0, sup_eq_left.2 h3, eB R le0]
  have pr : ∀ J : IdealSheaf k K, IsPrincipalAt (pullback F.X J) R → IsPrincipalSubmodule R (span R (J R₀)) := fun J ⟨g, hg⟩ => by
    rw [hIs.pull_at F.var h0 (hP.cen_loc c) (below hP F.var hR.1 c h0 c0)] at hg
    exact ⟨g, SetLike.coe_injective hg⟩
  have prr : IsPrincipalSubmodule R (span R (r R₀)) := by
    rw [er', eB R le0]
    exact (pr B ((hN.var F.var hBq.1).2.2.1 R hR.1)).mul ((pr b hpb).pow M)
  obtain ⟨g, hg⟩ := prr
  obtain ⟨R₁, ⟨hR₁, c₁⟩, -⟩ := hM.centre (hM.isModel_blowup (hM.self F).1 hrq) hw.1
  have hnR : IsNormal R := (hB.pt (isChartPoint_of_isNormalVariety (hN.var F.var hBq.1).1 hR.1)).2.1
  obtain ⟨sr, ⟨fr, hfr, efr⟩, br⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP F.var hrq.1 h0 c0
  have rpos : 0 < idealNorm F.X r w := hM.pos (hM.self F).1 hXo hrq.1 hrq.2.2 hw.1
  have l1 : R₁ ≤ R := le_of_isNormal_of_span_eq_singleton hIs hP F.var hrq.1 h0 c0 hR₁ c₁ c le0 hnR hfr (by rw [← efr]; exact rpos) hg
  obtain ⟨sB, ⟨jB, hjB, ejB⟩, -⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP F.var hBq.1 h0 c0
  obtain ⟨sb, ⟨bb, hbb, ebb⟩, -⟩ := exists_idealNorm_eq_seminorm_and_le hIs hP F.var hbq.1 h0 c0
  have no := hP.norm_ops F.var hBq.1 ((hIs.ops hbq.1 hbq.1).2.2.1 M) ⟨R₀, h0, c0⟩
  have nb := (hP.norm_ops F.var hbq.1 hbq.1 ⟨R₀, h0, c0⟩).2.2.1 M
  have vx : w.v (jB * bb ^ M) = idealNorm F.X r w := by
    rw [w.mul _ (c0.1 (sB hjB)) _ (c0.1 (pow_mem (sb hbb) M)), toFun_pow w (c0.1 (sb hbb)), ← ejB, ← ebb, ← nb,
      ← no.1]
    exact (idealNorm_eq_of_span_eq hIs hP F.var hrq.1 hBb h0 le0 c0 c er').symm
  have sp0 : ∀ f ∈ B R₀, f * bb ^ M ∈ r R₀ := fun f hf => by
    rw [← spanIn_eq_self hXo hrq.1 h0]
    show f * bb ^ M ∈ span R₀ (r R₀)
    rw [er R₀ le_rfl]
    exact mem_sup_left (mul_mem_mul (subset_span hf) (Submodule.pow_mem_pow _ (subset_span hbb) M))
  have l2 : R ≤ R₁ := le_of_seminorm_mul_maximal hB hIs hP hN F.var hBq.1 hrq.1 h0 c0 hR.1 c hR₁ c₁ hjB (pow_mem (sb hbb) M) sp0
    (by rw [vx]; exact rpos) (fun f hf => by rw [vx]; exact br f hf)
  obtain rfl := le_antisymm l2 l1
  refine ⟨isSeenMonomiallyAt_of_le hIs hP hN hBq.1 h0 c0 hR c ⟨hR₁, hR.2⟩ c₁ le_rfl hPB, isSeenMonomiallyAt_congr hPBb (fun R' hR' c' => ?_)
    (idealNorm_eq_of_span_eq hIs hP F.var hBb hrq.1 h0 le0 c0 c er'.symm)⟩
  obtain rfl := hP.cen_uniq (hN.var F.var hBq.1).1 hR'.1 hR.1 c' c
  have d := below hP F.var hR'.1 c' h0 c0
  rw [hIs.pull_at F.var h0 (hP.cen_loc c') d, hIs.pull_at F.var h0 (hP.cen_loc c') d]
  exact congrArg (fun N : Submodule R' K => (N : Set K)) er'.symm
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint
