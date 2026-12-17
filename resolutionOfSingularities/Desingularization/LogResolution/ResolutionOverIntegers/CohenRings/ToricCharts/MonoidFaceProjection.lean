import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialUniquenessAndUnitFace
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {r : ℕ}

theorem mem_span_iff_exists_sub (M : AddSubmonoid (Fin r → ℤ)) (x : Fin r → ℤ) :
    x ∈ Submodule.span ℤ (M : Set (Fin r → ℤ)) ↔ ∃ a ∈ M, ∃ b ∈ M, x = a - b := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨x, hx, 0, M.zero_mem, by simp⟩
    | zero => exact ⟨0, M.zero_mem, 0, M.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', rfl⟩ := hy
      exact ⟨a + a', M.add_mem ha ha', b + b', M.add_mem hb hb', by abel⟩
    | smul n x _ hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · exact ⟨m • a, M.nsmul_mem ha m, m • b, M.nsmul_mem hb m, by
          rw [smul_sub, natCast_zsmul, natCast_zsmul]⟩
      · exact ⟨m • b, M.nsmul_mem hb m, m • a, M.nsmul_mem ha m, by
          rw [neg_smul, smul_sub, neg_sub, natCast_zsmul, natCast_zsmul]⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)

theorem exists_sub_eq_of_closure_eq_top (M : AddSubmonoid (Fin r → ℤ))
    (hM : AddSubgroup.closure (M : Set (Fin r → ℤ)) = ⊤)
    (x : Fin r → ℤ) : ∃ a ∈ M, ∃ b ∈ M, x = a - b := by
  have hx : x ∈ AddSubgroup.closure (M : Set (Fin r → ℤ)) := hM ▸ AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, M.zero_mem, by simp⟩
  | zero => exact ⟨0, M.zero_mem, 0, M.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', M.add_mem ha ha', b + b', M.add_mem hb hb', by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

section
variable {Q : AddSubmonoid (Fin r → ℤ)} (hQ : IsToric Q) {Fc : AddSubmonoid (Fin r → ℤ)} (hFQ : Fc ≤ Q)
  (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Fc → a ∈ Fc)
include hQ hFQ hface

theorem mem_span_face_of_nsmul_mem (x : Fin r → ℤ) (n : ℕ) (hn : 0 < n)
    (hx : n • x ∈ Submodule.span ℤ (Fc : Set (Fin r → ℤ))) :
    x ∈ Submodule.span ℤ (Fc : Set (Fin r → ℤ)) := by
  obtain ⟨a, ha, b, hb, hab⟩ := (mem_span_iff_exists_sub Fc _).1 hx
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : (k + 1) • (x + b) = a + k • b := by
    rw [smul_add, hab, succ_nsmul]; abel
  have hxb : x + b ∈ Q :=
    hQ.2.1 _ (k + 1) hn (h1 ▸ Q.add_mem (hFQ ha) (Q.nsmul_mem (hFQ hb) _))
  have hF1 : (k + 1) • (x + b) ∈ Fc := h1 ▸ Fc.add_mem ha (Fc.nsmul_mem hb _)
  rw [succ_nsmul'] at hF1
  have hxbF : x + b ∈ Fc := hface _ hxb _ (Q.nsmul_mem hxb k) hF1
  have hxe : x = (x + b) - b := by abel
  rw [hxe]
  exact Submodule.sub_mem _ (Submodule.subset_span hxbF) (Submodule.subset_span hb)

theorem mem_face_of_mem_span_face (q : Fin r → ℤ) (hq : q ∈ Q)
    (hG : q ∈ Submodule.span ℤ (Fc : Set (Fin r → ℤ))) : q ∈ Fc := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_span_iff_exists_sub Fc _).1 hG
  have h : (a - b) + b = a := by abel
  exact hface _ hq _ (hFQ hb) (by rw [h]; exact ha)

theorem isAddTorsionFree_quotient_span_face :
    IsAddTorsionFree ((Fin r → ℤ) ⧸ Submodule.span ℤ (Fc : Set (Fin r → ℤ))) := by
  refine ⟨fun n hn x y _ hxy => ?_⟩
  induction x using Submodule.Quotient.induction_on with | H a => ?_
  induction y using Submodule.Quotient.induction_on with | H b => ?_
  rw [← natCast_zsmul, ← natCast_zsmul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq, ← smul_sub, natCast_zsmul] at hxy
  rw [Submodule.Quotient.eq]
  exact mem_span_face_of_nsmul_mem hQ hFQ hface _ n (Nat.pos_of_ne_zero hn) hxy

end

section
variable {Q : AddSubmonoid (Fin r → ℤ)} (hQ : IsToric Q) {Fc : AddSubmonoid (Fin r → ℤ)} (hFQ : Fc ≤ Q)
  (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Fc → a ∈ Fc)
include hQ hFQ hface

theorem exists_splitting_span_face : ∃ (rb f : ℕ) (pb : (Fin r → ℤ) →+ (Fin rb → ℤ)) (σ : (Fin rb → ℤ) →+ (Fin r → ℤ))
    (γ : (Fin r → ℤ) →+ (Fin f → ℤ)) (g : Fin f → (Fin r → ℤ)),
    rb + f = r ∧ (∀ a, pb (σ a) = a) ∧ (∀ x, x = σ (pb x) + ∑ i, γ x i • g i) ∧
    (∀ i, g i ∈ Submodule.span ℤ (Fc : Set (Fin r → ℤ))) ∧
    (∀ x, pb x = 0 ↔ x ∈ Submodule.span ℤ (Fc : Set (Fin r → ℤ))) ∧
    Function.Bijective (fun x => (pb x, γ x)) := by
  set G := Submodule.span ℤ (Fc : Set (Fin r → ℤ)) with hGdef
  letI : IsAddTorsionFree ((Fin r → ℤ) ⧸ G) := isAddTorsionFree_quotient_span_face hQ hFQ hface
  letI : HasUniqueDiv ((Fin r → ℤ) ⧸ G) :=
    ⟨fun _ hn x y hxy => eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all x y) hxy⟩
  letI : Module.Free ℤ ((Fin r → ℤ) ⧸ G) := Module.free_of_finite_type_torsion_free'
  let bM := Module.finBasis ℤ ((Fin r → ℤ) ⧸ G)
  let bG := Module.finBasis ℤ G
  let pbL : (Fin r → ℤ) →ₗ[ℤ] (Fin (Module.finrank ℤ ((Fin r → ℤ) ⧸ G)) → ℤ) :=
    bM.equivFun.toLinearMap ∘ₗ G.mkQ
  let lift : Fin (Module.finrank ℤ ((Fin r → ℤ) ⧸ G)) → (Fin r → ℤ) :=
    fun i => (G.mkQ_surjective (bM i)).choose
  have hlift : ∀ i, G.mkQ (lift i) = bM i := fun i => (G.mkQ_surjective (bM i)).choose_spec
  let σL : (Fin (Module.finrank ℤ ((Fin r → ℤ) ⧸ G)) → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
    (Pi.basisFun ℤ _).constr ℤ lift
  have hpσ : ∀ a, pbL (σL a) = a := by
    have h : pbL ∘ₗ σL = LinearMap.id := by
      refine (Pi.basisFun ℤ _).ext fun i => ?_
      have h1 : σL ((Pi.basisFun ℤ _) i) = lift i := Module.Basis.constr_basis _ _ _ _
      rw [LinearMap.comp_apply, h1, LinearMap.id_apply]
      show bM.equivFun (G.mkQ (lift i)) = _
      rw [hlift]
      ext j
      simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
    intro a
    exact LinearMap.congr_fun h a
  have hker : ∀ x, pbL x = 0 ↔ x ∈ G := by
    intro x
    constructor
    · intro h0
      have h1 : G.mkQ x = 0 := by
        have h2 := congrArg bM.equivFun.symm h0
        simpa [pbL] using h2
      exact (Submodule.Quotient.mk_eq_zero G).1 h1
    · intro hx
      show bM.equivFun (G.mkQ x) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero G).2 hx, map_zero]
  let τ : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.id - σL ∘ₗ pbL
  have hρ : ∀ x, τ x ∈ G := by
    intro x
    apply (hker _).1
    simp only [τ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, hpσ,
      sub_self]
  let ρ : (Fin r → ℤ) →ₗ[ℤ] G := LinearMap.codRestrict G τ hρ
  have hρv : ∀ x, ((ρ x : G) : Fin r → ℤ) = x - σL (pbL x) := fun x => rfl
  let γL : (Fin r → ℤ) →ₗ[ℤ] (Fin (Module.finrank ℤ G) → ℤ) := bG.equivFun.toLinearMap ∘ₗ ρ
  refine ⟨Module.finrank ℤ ((Fin r → ℤ) ⧸ G), Module.finrank ℤ G, pbL.toAddMonoidHom,
    σL.toAddMonoidHom, γL.toAddMonoidHom, fun i => (bG i : Fin r → ℤ), ?_, fun a => hpσ a, ?_,
    fun i => (bG i).2, fun x => hker x, ?_⟩
  · have h := Submodule.finrank_quotient_add_finrank G
    rw [Module.finrank_fin_fun] at h
    exact h
  · intro x
    have h := congrArg Subtype.val (bG.sum_equivFun (ρ x))
    push_cast at h
    show x = σL (pbL x) + ∑ i, (bG.equivFun (ρ x)) i • ((bG i : G) : Fin r → ℤ)
    rw [h, hρv]; abel
  · constructor
    · intro x y hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h3 : ρ x = ρ y := bG.equivFun.injective h2
      have h4 : x - σL (pbL x) = y - σL (pbL y) := by rw [← hρv, ← hρv, h3]
      have h1' : pbL x = pbL y := h1
      rw [h1'] at h4
      exact sub_left_injective h4
    · rintro ⟨a, m⟩
      refine ⟨σL a + ((bG.equivFun.symm m : G) : Fin r → ℤ), ?_⟩
      have hm0 : pbL ((bG.equivFun.symm m : G) : Fin r → ℤ) = 0 :=
        (hker _).2 (bG.equivFun.symm m).2
      have hp : pbL (σL a + ((bG.equivFun.symm m : G) : Fin r → ℤ)) = a := by
        rw [map_add, hpσ, hm0, add_zero]
      refine Prod.ext hp ?_
      show bG.equivFun (ρ _) = m
      have h5 : ρ (σL a + ((bG.equivFun.symm m : G) : Fin r → ℤ)) = bG.equivFun.symm m := by
        apply Subtype.ext
        rw [hρv, hp]; abel
      rw [h5, LinearEquiv.apply_symm_apply]

end

section
variable {Q : AddSubmonoid (Fin r → ℤ)} (hQ : IsToric Q) {Fc : AddSubmonoid (Fin r → ℤ)} (hFQ : Fc ≤ Q)
  (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Fc → a ∈ Fc) {rb : ℕ} (pb : (Fin r → ℤ) →+ (Fin rb → ℤ))
  (σ : (Fin rb → ℤ) →+ (Fin r → ℤ)) (hpσ : ∀ a, pb (σ a) = a)
  (hker : ∀ x, pb x = 0 ↔ x ∈ Submodule.span ℤ (Fc : Set (Fin r → ℤ)))
include hQ hFQ hface hpσ hker

theorem projection_eq_zero_iff_mem_face (q : Fin r → ℤ) (hq : q ∈ Q) : pb q = 0 ↔ q ∈ Fc :=
  ⟨fun h => mem_face_of_mem_span_face hQ hFQ hface q hq ((hker q).1 h),
    fun h => (hker q).2 (Submodule.subset_span h)⟩

theorem isToric_map_projection : IsToric (Q.map pb) := by
  refine ⟨hQ.1.map pb, ?_, ?_⟩
  · intro a n hn ha
    obtain ⟨q, hq, hqa⟩ := AddSubmonoid.mem_map.1 ha
    have h0 : pb (n • σ a - q) = 0 := by rw [map_sub, map_nsmul, hpσ, hqa, sub_self]
    obtain ⟨a', ha', b', hb', hab⟩ := (mem_span_iff_exists_sub Fc _).1 ((hker _).1 h0)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : (k + 1) • (σ a + b') = q + a' + k • b' := by
      have h2 : (k + 1) • σ a = q + (a' - b') := by rw [← hab]; abel
      rw [smul_add, h2, succ_nsmul]; abel
    have hx : σ a + b' ∈ Q := hQ.2.1 _ (k + 1) hn
      (h1 ▸ Q.add_mem (Q.add_mem hq (hFQ ha')) (Q.nsmul_mem (hFQ hb') k))
    refine AddSubmonoid.mem_map.2 ⟨σ a + b', hx, ?_⟩
    rw [map_add, hpσ, (hker b').2 (Submodule.subset_span hb'), add_zero]
  · rw [eq_top_iff]
    intro a _
    obtain ⟨q1, hq1, q2, hq2, h12⟩ := exists_sub_eq_of_closure_eq_top Q hQ.2.2 (σ a)
    have h : a = pb q1 - pb q2 := by rw [← map_sub, ← h12, hpσ]
    rw [h]
    exact AddSubgroup.sub_mem _
      (AddSubgroup.subset_closure (AddSubmonoid.mem_map_of_mem pb hq1))
      (AddSubgroup.subset_closure (AddSubmonoid.mem_map_of_mem pb hq2))

theorem isSharp_map_projection : IsSharp (Q.map pb) := by
  intro a ha hna
  obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha
  obtain ⟨q', hq', hq'a⟩ := AddSubmonoid.mem_map.1 hna
  have h0 : pb (q + q') = 0 := by rw [map_add, hq'a, add_neg_cancel]
  have hF : q + q' ∈ Fc :=
    (projection_eq_zero_iff_mem_face hQ hFQ hface pb σ hpσ hker _ (Q.add_mem hq hq')).1 h0
  exact (projection_eq_zero_iff_mem_face hQ hFQ hface pb σ hpσ hker q hq).2 (hface q hq q' hq' hF)

theorem isInterior_map_projection (α : Fin r → ℤ) (hα : IsInterior Q α) :
    IsInterior (Q.map pb) (pb α) := by
  refine ⟨AddSubmonoid.mem_map_of_mem pb hα.1, fun a ha => ?_⟩
  obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha
  obtain ⟨n, hn⟩ := hα.2 q hq
  exact ⟨n, by rw [← map_nsmul, ← map_sub]; exact AddSubmonoid.mem_map_of_mem pb hn⟩

end

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
