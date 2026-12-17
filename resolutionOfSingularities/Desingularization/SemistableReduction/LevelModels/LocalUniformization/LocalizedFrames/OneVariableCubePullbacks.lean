import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwisePrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SeeEquivalence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PullbackIdeal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'}

theorem isUnitIn_of_isUnitIn_map {R : Subalgebra vk.integer K} {f : K} (h : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i f)) : IsUnitIn R f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun e => h2 (by simp [e]), ?_⟩
  · obtain ⟨x, hx, e⟩ := Subalgebra.mem_map.1 h1
    rwa [← i.toRingHom.injective e]
  · obtain ⟨x, hx, e⟩ := Subalgebra.mem_map.1 h3
    rw [← map_inv₀] at e
    rwa [← i.toRingHom.injective e]

theorem isUnitIn_comap_iff {S : Subalgebra vk.integer K'} {f : K} : IsUnitIn (S.comap (i.restrictScalars vk.integer)) f ↔ IsUnitIn S (i f) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, AlgHom.coe_restrictScalars', map_inv₀, ne_eq, map_eq_zero]

theorem dominates_comap_of_dominates_map {S : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K} (h : Dominates S (R.map (i.restrictScalars vk.integer))) :
    Dominates (S.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), fun x hx => ?_⟩
  have hm : i x ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) := ⟨Subalgebra.mem_map.2 ⟨x, hx.1, rfl⟩, fun hu => hx.2 (isUnitIn_of_isUnitIn_map hu)⟩
  obtain ⟨a, b⟩ := h.2 hm
  exact ⟨a, fun hu => b (isUnitIn_comap_iff.1 hu)⟩

theorem isLocalSubalgebra_comap {S : Subalgebra vk.integer K'} (h : CommutativeAlgebra.IsLocalSubalgebra S) : CommutativeAlgebra.IsLocalSubalgebra (S.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rcases h (i x) hx with hu | hu
  · exact Or.inl (isUnitIn_comap_iff.2 hu)
  · right
    apply isUnitIn_comap_iff.2
    simpa [map_sub, map_one] using hu

theorem dominates_map {R S : Subalgebra vk.integer K} (h : Dominates S R) : Dominates (S.map (i.restrictScalars vk.integer)) (R.map (i.restrictScalars vk.integer)) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro _ ⟨hx, hn⟩
  obtain ⟨x, hxR, rfl⟩ := Subalgebra.mem_map.1 hx
  have hxn : x ∈ nonunitsIn R := ⟨hxR, fun hu => hn ⟨hx, (map_ne_zero _).2 hu.2.1, by
    rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨_, hu.2.2, rfl⟩⟩⟩
  have := h.2 hxn
  exact ⟨Subalgebra.mem_map.2 ⟨x, this.1, rfl⟩, fun hu => this.2 (isUnitIn_of_isUnitIn_map hu)⟩

theorem dominates_trans {R S T : Subalgebra vk.integer K} (h1 : Dominates T S) (h2 : Dominates S R) : Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCenter_comap_of_isRestriction {u : SeminormPoint vk K'} {w : SeminormPoint vk K} {z} (hr : IsRestriction i u w) (hz : u.HasCenter z) :
    w.HasCenter (z.comap (i.restrictScalars vk.integer)) := by
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · rw [hr.1]; exact hz.1 hx
  · rw [hr.2 f, isUnitIn_comap_iff]; exact hz.2 (i f) hf

theorem hasCenter_of_isRestriction_of_dominates {u : SeminormPoint vk K'} {w : SeminormPoint vk K} {z y} (hr : IsRestriction i u w) (hz : u.HasCenter z)
    (hd : Dominates z (y.map (i.restrictScalars vk.integer))) : w.HasCenter y :=
  hasCenter_of_dominates (hasCenter_comap_of_isRestriction hr hz) (dominates_comap_of_dominates_map hd)

theorem eq_of_isRestriction {u : SeminormPoint vk K'} {w w' : SeminormPoint vk K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  obtain ⟨e1, e2⟩ := h
  obtain ⟨e1', e2'⟩ := h'
  simp only at e1 e2 e1' e2'
  subst e1 e1'
  have : v = v' := funext fun f => (e2 f).trans (e2' f).symm
  subst this; rfl

theorem span_image_span {y : Subalgebra vk.integer K} {z : Subalgebra vk.integer K'} (h : y.map (i.restrictScalars vk.integer) ≤ z) (S : Set K) :
    Submodule.span z (i '' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span y S)) = Submodule.span z (i '' S) := by
  apply le_antisymm _ (span_mono (Set.image_mono subset_span))
  rw [span_le]
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ Submodule.span y S at hx
  induction hx using span_induction with
  | mem x hx => exact subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul r x _ a =>
    have hr : i r ∈ z := h (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
    change i ((r : K) * x) ∈ _
    rw [map_mul]
    exact smul_mem _ (⟨i r, hr⟩ : z) a

theorem span_image_eq_span_singleton_of_span_eq {y : Subalgebra vk.integer K} {z : Subalgebra vk.integer K'} (h : y.map (i.restrictScalars vk.integer) ≤ z) {S : Set K} {g : K}
    (e : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span y S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span y {g}) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z (i '' S) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {i g} := by
  show (Submodule.span z (i '' S) : Set K') = Submodule.span z {i g}
  rw [← span_image_span h S, e, span_image_span h, Set.image_singleton]

end
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'}

theorem pullbackIdeal_eq_span_image_of_dominates (hv : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R₀} (h₀ : R₀ ∈ X)
    {z : Subalgebra vk.integer K'} (hz : CommutativeAlgebra.IsLocalSubalgebra z) (hd : Dominates z (R₀.map (i.restrictScalars vk.integer))) (J : IdealSheaf vk K) :
    pullbackIdeal i X J z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z (i '' J R₀) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R, hR, hdR, f, hf, rfl⟩
    have := hv.dom_eq hX hR h₀ (isLocalSubalgebra_comap hz) (dominates_comap_of_dominates_map hdR) (dominates_comap_of_dominates_map hd)
    subst this
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₀, h₀, hd, f, hf, rfl⟩

theorem span_pullbackIdeal_idealMul (hv : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R₀} (h₀ : R₀ ∈ X)
    {z : Subalgebra vk.integer K'} (hz : CommutativeAlgebra.IsLocalSubalgebra z) (hd : Dominates z (R₀.map (i.restrictScalars vk.integer))) (a b : IdealSheaf vk K) :
    Submodule.span z (pullbackIdeal i X (idealMul a b) z) = Submodule.span z (pullbackIdeal i X a z) * Submodule.span z (pullbackIdeal i X b z) := by
  rw [pullbackIdeal_eq_span_image_of_dominates hv hX h₀ hz hd, pullbackIdeal_eq_span_image_of_dominates hv hX h₀ hz hd, pullbackIdeal_eq_span_image_of_dominates hv hX h₀ hz hd]
  simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, span_span]
  unfold idealMul
  rw [span_image_span hd.1, span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact ⟨i p, ⟨p, hp, rfl⟩, i q, ⟨q, hq, rfl⟩, (map_mul i p q).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨p * q, ⟨p, hp, q, hq, rfl⟩, map_mul i p q⟩

theorem pullbackIdeal_eq_coe_span_self (i : K →ₐ[k] K') (X : ModelSpace vk K) (J : IdealSheaf vk K) (z : Subalgebra vk.integer K') :
    pullbackIdeal i X J z = ((Submodule.span z (pullbackIdeal i X J z) : Submodule z K') : Set K') := by
  unfold pullbackIdeal Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [span_span]

theorem span_singleton_pow (R : Subalgebra vk.integer K) (x : K) (n : ℕ) : Submodule.span R {x} ^ n = Submodule.span R {x ^ n} := by
  induction n with
  | zero => simp [Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem pow_principal_eq_principal_pow (x : K) (n : ℕ) : (principalIdeal x : IdealSheaf vk K) = principalIdeal x ∧ idealPow (principalIdeal x) n = (principalIdeal (x ^ n) : IdealSheaf vk K) := by
  refine ⟨rfl, funext fun R => ?_⟩
  show ((Submodule.span R ((Submodule.span R {x} : Submodule R K) : Set K) ^ n : Submodule R K) : Set K) = (Submodule.span R {x ^ n} : Set K)
  rw [span_span, span_singleton_pow]

end
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isLocalSubalgebra_of_mem (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R}
    (h : R ∈ X) : CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := L.var.pt hX h
  exact (L.base.spec_iff.1 hA).1

theorem exists_finite_generators_of_isCoherentIdealSheaf (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {X : ModelSpace vk K} (hXo : IsOpenSubspace X X) {J}
    (hJ : IsCoherentIdealSheaf X J) {R} (h : R ∈ X) : J R ⊆ R ∧ ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ J R ∧
      J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T ∧ ∃ f ∈ T, f ≠ 0 := by
  obtain ⟨hs, -, T, hT, ⟨f, hf, hf0⟩, e⟩ := L.idls.at_pt hXo hJ h
  refine ⟨hs, T, hT, ⟨f, hf⟩, fun x hx => ?_, e, f, hf, hf0⟩
  rw [e]; exact subset_span hx

theorem exists_span_singleton_of_mul_eq_span_singleton (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {z : Subalgebra vk.integer K} (hz : CommutativeAlgebra.IsLocalSubalgebra z)
    {I J : Submodule z K} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) {g : K} (h : I * J = Submodule.span z {g}) :
    (∃ a, I = Submodule.span z {a}) ∧ ∃ b, J = Submodule.span z {b} := by
  have hg : g ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    have : x * y ∈ I * J := Submodule.mul_mem_mul hx hy
    rw [h, Set.singleton_zero, span_zero, mem_bot] at this
    exact mul_ne_zero hx0 hy0 this
  obtain ⟨a, -, ha⟩ := L.base.princ_factor hz hg h
  obtain ⟨b, -, hb⟩ := L.base.princ_factor hz hg (by rw [mul_comm]; exact h)
  exact ⟨⟨a, ha⟩, b, hb⟩

variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem exists_dominates_map_of_isCubeInOneVariable (hc : IsCubeInOneVariable A B i T N) {R₁} (h₁ : R₁ ∈ B.variety) : ∃ R₀ ∈ A.variety, Dominates R₁ (R₀.map (i.restrictScalars vk.integer)) := by
  have h := h₁
  change R₁ ∈ B.F.X at h
  rw [hc.X_eq] at h
  obtain ⟨R, hR, hd, -⟩ := h
  exact ⟨R, hR, hd⟩

theorem pullback_pullbackIdeal (L : AlgebraicLemmas vk) (hc : IsCubeInOneVariable A B i T N) {R₁} (h₁ : R₁ ∈ B.variety) {z} (hz : CommutativeAlgebra.IsLocalSubalgebra z)
    (hd : Dominates z R₁) (J : IdealSheaf vk A.K) : pullback B.variety (pullbackIdeal i A.variety J) z = pullbackIdeal i A.variety J z := by
  obtain ⟨R₀, h₀, d₀⟩ := exists_dominates_map_of_isCubeInOneVariable hc h₁
  rw [L.idls.pull_at B.F.var h₁ hz hd, pullbackIdeal_eq_span_image_of_dominates L.var A.F.var h₀ (isLocalSubalgebra_of_mem L B.F.var h₁) d₀,
    pullbackIdeal_eq_span_image_of_dominates L.var A.F.var h₀ hz (dominates_trans hd d₀)]
  exact congrArg (fun N : Submodule z B.K => (N : Set B.K)) (span_span_of_le hd.1 (i '' J R₀))

theorem span_pullbackIdeal_ne_bot (L : AlgebraicLemmas vk) {R₀} (h₀ : R₀ ∈ A.variety) {z : Subalgebra vk.integer B.K} (hz : CommutativeAlgebra.IsLocalSubalgebra z)
    (hd : Dominates z (R₀.map (i.restrictScalars vk.integer))) {J} (hJ : IsCoherentIdealSheaf A.variety J) : Submodule.span z (pullbackIdeal i A.variety J z) ≠ ⊥ := by
  obtain ⟨-, T', -, -, hGensSubset, -, f, hf, hf0⟩ := exists_finite_generators_of_isCoherentIdealSheaf L (isOpenSubspace_of_subset A.F.inv subset_rfl) hJ h₀
  rw [pullbackIdeal_eq_span_image_of_dominates L.var A.F.var h₀ hz hd]
  intro h
  have : i f ∈ Submodule.span z (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z (i '' J R₀)) := subset_span (subset_span ⟨f, hGensSubset hf, rfl⟩)
  rw [h, mem_bot, map_eq_zero] at this
  exact hf0 this

theorem toFun_eq_idealNorm_of_isRestriction (L : AlgebraicLemmas vk) {u : B.Point} {w : A.Point} (hw : IsRestriction i u w) {z} (hz : u.HasCenter z) {R₀}
    (h₀ : R₀ ∈ A.variety) (hd : Dominates z (R₀.map (i.restrictScalars vk.integer))) {J} (hJ : IsCoherentIdealSheaf A.variety J) {f}
    (hf : pullbackIdeal i A.variety J z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {f}) : u.v f = A.idealNorm J w ∧ f ∈ z := by
  have zl := L.valuation_point.cen_loc hz
  have cw : w.HasCenter R₀ := hasCenter_of_isRestriction_of_dominates hw hz hd
  obtain ⟨hsub, T', hTf, hTne, hGensSubset, eT, -⟩ := exists_finite_generators_of_isCoherentIdealSheaf L (isOpenSubspace_of_subset A.F.inv subset_rfl) hJ h₀
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := L.valuation_point.norm A.F.var h₀ cw hTf hTne (hGensSubset.trans hsub) eT
  have e := pullbackIdeal_eq_span_image_of_dominates L.var A.F.var h₀ zl hd J
  rw [hf] at e
  have him : i '' J R₀ ⊆ z := by
    rintro _ ⟨x, hx, rfl⟩; exact hd.1 (Subalgebra.mem_map.2 ⟨x, hsub hx, rfl⟩)
  have hf1 : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z (i '' J R₀) := by
    have : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {f} := subset_span (Set.mem_singleton f)
    rwa [e] at this
  have hn : 0 ≤ A.idealNorm J w := by show 0 ≤ idealNorm A.F.X J w; rw [hg]; exact w.nonneg g
  have hv := toFun_le_of_mem_span hz him hn (by rintro _ ⟨x, hx, rfl⟩; rw [← hw.2 x]; exact hle x hx) f hf1
  refine ⟨le_antisymm hv.2 ?_, hv.1⟩
  show idealNorm A.F.X J w ≤ u.v f
  rw [hg, hw.2 g]
  have : i g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {f} := by rw [e]; exact subset_span ⟨g, hGensSubset hgT, rfl⟩
  obtain ⟨r, hr⟩ := mem_span_singleton.1 this
  rw [← hr]
  show u.v ((r : B.K) * f) ≤ u.v f
  rw [u.mul _ (hz.1 r.2) _ (hz.1 hv.1)]
  have := (hz.2 r r.2).1
  nlinarith [u.nonneg r, u.nonneg f]

theorem idealNorm_pos_of_isAdmissibleIdeal (L : AlgebraicLemmas vk) {J} (hJ : A.F.IsAdmissibleIdeal A.variety J) {w} (hw : w ∈ A.F.tube A.variety) : 0 < A.idealNorm J w :=
  L.model.pos (L.model.self A.F).1 (isOpenSubspace_of_subset A.F.inv subset_rfl) hJ.1 hJ.2.2 hw

theorem isStableIdeal_pullbackIdeal (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i T N) {J} (hJ : A.IsStableIdeal J) : B.IsStableIdeal (pullbackIdeal i A.variety J) :=
  (Fm.cube_properties A B i Unit _ _ hc).2.2.2.1 J hJ

theorem isStableIdeal_principalIdeal (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i T N) : B.IsStableIdeal (principalIdeal T) :=
  ((Fm.cube_properties A B i Unit _ _ hc).2.2.2.2.2.1 ()).1

theorem mem_of_isCubeInOneVariable (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i T N) {R₁} (h₁ : R₁ ∈ B.variety) : T ∈ R₁ :=
  ((Fm.cube_properties A B i Unit _ _ hc).2.2.2.2.2.1 ()).2 R₁ h₁ |>.1

theorem isStableIdeal_principalIdeal_pow_and_levelIdeal (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hc : IsCubeInOneVariable A B i T N) {a b} (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (M : ℕ) :
    B.IsStableIdeal (principalIdeal (T ^ M)) ∧ B.IsStableIdeal (levelIdeal i A.variety T M a b) := by
  have hT : B.IsStableIdeal (principalIdeal (T ^ M)) := by
    rw [← (pow_principal_eq_principal_pow T M).2]; exact ((C.see.st B).2.2 _ _ (isStableIdeal_principalIdeal Fm hc) (isStableIdeal_principalIdeal Fm hc)).2.2 M
  exact ⟨hT, ((C.see.st B).2.2 _ _ ((C.see.st B).2.2 _ _ hT (isStableIdeal_pullbackIdeal Fm hc hb)).1 (isStableIdeal_pullbackIdeal Fm hc ha)).2.1⟩

theorem isStableIdeal_idealMul_idealMul (C : LogTaylorCalculus vk) {a b c : IdealSheaf vk A.K} (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (hc : A.IsStableIdeal c) :
    A.IsStableIdeal (idealMul a (idealMul b c)) :=
  ((C.see.st A).2.2 _ _ ha ((C.see.st A).2.2 _ _ hb hc).1).1

theorem isStableIdeal_wallBlowupIdeal (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hc : IsCubeInOneVariable A B i T N) {s a b c} (hs : A.IsStableIdeal s) (ha : A.IsStableIdeal a)
    (hb : A.IsStableIdeal b) (hc' : A.IsStableIdeal c) (M : ℕ) : B.IsStableIdeal (wallBlowupIdeal A B i T s a b c M) :=
  ((C.see.st B).2.2 _ _ (isStableIdeal_pullbackIdeal Fm hc hs)
    ((C.see.st B).2.2 _ _ (isStableIdeal_pullbackIdeal Fm hc (isStableIdeal_idealMul_idealMul C ha hb hc')) (isStableIdeal_principalIdeal_pow_and_levelIdeal Fm C hc ha hb M).2).1).1

end
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isLocalSubalgebra_and_exists_dominates_of_mem (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {X : ModelSpace vk K} {J : IdealSheaf vk K} {y}
    (h : y ∈ normalizedBlowup X J) : CommutativeAlgebra.IsLocalSubalgebra y ∧ ∃ R ∈ X, Dominates y R := by
  obtain ⟨R, hR, -, -, -, A, -, hA, d⟩ := h
  exact ⟨(L.base.spec_iff.1 hA).1, R, hR, d⟩

variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem isPrincipalAt_pullbackIdeal_of_dominates (L : AlgebraicLemmas vk) {g : IdealSheaf vk A.K} {y : Subalgebra vk.integer A.K} (hy : CommutativeAlgebra.IsLocalSubalgebra y) {R₀} (h₀ : R₀ ∈ A.variety)
    (hy0 : Dominates y R₀) (hp : IsPrincipalAt (pullback A.variety g) y) {z : Subalgebra vk.integer B.K} (hz : CommutativeAlgebra.IsLocalSubalgebra z)
    (hd : Dominates z (y.map (i.restrictScalars vk.integer))) : IsPrincipalAt (pullbackIdeal i A.variety g) z := by
  obtain ⟨h, eh⟩ := hp
  rw [L.idls.pull_at A.F.var h₀ hy hy0] at eh
  exact ⟨i h, by rw [pullbackIdeal_eq_span_image_of_dominates L.var A.F.var h₀ hz (dominates_trans hd (dominates_map hy0))]; exact span_image_eq_span_singleton_of_span_eq hd.1 eh⟩

theorem isPrincipalAt_of_isCenterOnModel (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) {s a b c : IdealSheaf vk A.K} {M : ℕ}
    (hc : IsCubeInOneVariable A B i T N) (hs : A.IsStableIdeal s) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (hcc : A.IsStableIdeal c) {u : B.Point}
    {z} (hz : IsCenterOnModel B.F (wallBlowupIdeal A B i T s a b c M) u z) :
    ∃ R₁ ∈ B.variety, Dominates z R₁ ∧ ∃ R₀ ∈ A.variety, Dominates z (R₀.map (i.restrictScalars vk.integer)) ∧ CommutativeAlgebra.IsLocalSubalgebra z ∧ T ∈ z ∧
      IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety s)) z ∧ IsPrincipalAt (pullback B.variety (levelIdeal i A.variety T M a b)) z ∧
      (∃ f, pullbackIdeal i A.variety a z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {f}) ∧ (∃ g, pullbackIdeal i A.variety b z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {g}) ∧
      ∃ g, pullbackIdeal i A.variety c z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {g} := by
  have hQ := (isStableIdeal_wallBlowupIdeal Fm C hc hs ha hb hcc M).1
  have zl : CommutativeAlgebra.IsLocalSubalgebra z := L.valuation_point.cen_loc hz.2
  obtain ⟨-, R₁, h₁, d₁⟩ := isLocalSubalgebra_and_exists_dominates_of_mem L hz.1
  obtain ⟨R₀, h₀, d₀⟩ := exists_dominates_map_of_isCubeInOneVariable hc h₁
  have hd : Dominates z (R₀.map (i.restrictScalars vk.integer)) := dominates_trans d₁ d₀
  have hsP := isStableIdeal_pullbackIdeal Fm hc hs
  have hbc : A.IsStableIdeal (idealMul b c) := ((C.see.st A).2.2 _ _ hb hcc).1
  have hP := isStableIdeal_pullbackIdeal Fm hc (isStableIdeal_idealMul_idealMul C ha hb hcc)
  have hW := isStableIdeal_principalIdeal_pow_and_levelIdeal Fm C hc ha hb M
  have hpQ : IsPrincipalAt (pullback B.variety (wallBlowupIdeal A B i T s a b c M)) z := (L.normalizedBlowup_properties.var B.F.var hQ.1).2.2.1 z hz.1
  obtain ⟨hps, hpr⟩ := (C.cn.pr_mul (a := pullbackIdeal i A.variety s)
    (b := idealMul (pullbackIdeal i A.variety (idealMul a (idealMul b c))) (levelIdeal i A.variety T M a b)) hQ hsP.1
    ((C.see.st B).2.2 _ _ hP hW.2).1.1 hz.1).1 hpQ
  obtain ⟨hpP, hpW⟩ := (C.cn.pr_mul hQ hP.1 hW.2.1 hz.1).1 hpr
  obtain ⟨g₀, hg₀⟩ := hpP
  erw [pullback_pullbackIdeal L hc h₁ zl d₁] at hg₀
  have e1 := span_pullbackIdeal_idealMul L.var A.F.var h₀ zl hd a (idealMul b c)
  rw [hg₀] at e1
  obtain ⟨⟨f, hf⟩, ⟨x₁, hx₁⟩⟩ := exists_span_singleton_of_mul_eq_span_singleton L zl (span_pullbackIdeal_ne_bot L h₀ zl hd ha.1.1) (span_pullbackIdeal_ne_bot L h₀ zl hd hbc.1.1)
    (e1.symm.trans (span_span ..))
  have e2 := span_pullbackIdeal_idealMul L.var A.F.var h₀ zl hd b c
  rw [hx₁] at e2
  obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := exists_span_singleton_of_mul_eq_span_singleton L zl (span_pullbackIdeal_ne_bot L h₀ zl hd hb.1.1) (span_pullbackIdeal_ne_bot L h₀ zl hd hcc.1.1) e2.symm
  refine ⟨R₁, h₁, d₁, R₀, h₀, hd, zl, d₁.1 (mem_of_isCubeInOneVariable Fm hc h₁), hps, hpW, ⟨f, ?_⟩, ⟨g, ?_⟩, ⟨g', ?_⟩⟩
  · rw [pullbackIdeal_eq_coe_span_self, hf]; rfl
  · rw [pullbackIdeal_eq_coe_span_self, hg]; rfl
  · rw [pullbackIdeal_eq_coe_span_self, hg']; rfl

end
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem mem_wallBlowup_iff_liesOverOnWall (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) {s H a b c : IdealSheaf vk A.K} {V : ModelSpace vk A.K} {M e : ℕ}
    (hc : IsCubeInOneVariable A B i T N) (hr : IsRadiusFunction A s V H a b c M e) {u : B.Point} (hu : u ∈ B.F.tube B.variety) {z}
    (hz : IsCenterOnModel B.F (wallBlowupIdeal A B i T s a b c M) u z) :
    z ∈ wallBlowup A B i T s V a b c M ↔ ∃ w ∈ A.F.tube V, LiesOverOnWall A B i T M a b u w := by
  obtain ⟨hs, -, ha, hb, hcc⟩ := hr.st
  have cf := Fm.cube_properties A B i Unit _ _ hc
  have hQ := (isStableIdeal_wallBlowupIdeal Fm C hc hs ha hb hcc M).1
  have hsP := isStableIdeal_pullbackIdeal Fm hc hs
  obtain ⟨R₁, h₁, d₁, R₀, h₀, hd, zl, hTz, hps, hpW, ⟨f, hf⟩, ⟨g, hg⟩, -⟩ :=
    isPrincipalAt_of_isCenterOnModel L Fm C hc hs ha hb hcc hz
  have hTu : T ∈ u.R := hz.2.1 hTz
  constructor
  · rintro ⟨-, ⟨y, hyV, hdy⟩, f', g', hf', hg', hU⟩
    obtain ⟨w, hwt, hwr, -⟩ := cf.2.2.2.2.2.2.1 u hu
    have cy : w.HasCenter y := hasCenter_of_isRestriction_of_dominates hwr hz.2 hdy
    refine ⟨w, ⟨hwt.1, hwt.2.1, y, hyV, cy⟩, hu, hwt, hwr, ?_⟩
    obtain ⟨va, fz⟩ := toFun_eq_idealNorm_of_isRestriction L hwr hz.2 h₀ hd ha.1.1 hf'
    obtain ⟨vb, gz⟩ := toFun_eq_idealNorm_of_isRestriction L hwr hz.2 h₀ hd hb.1.1 hg'
    rw [← va, ← vb]
    have hf0 : f' ≠ 0 := by rintro rfl; exact hU.2.1 (div_zero _)
    have hx1 : u.v (T ^ M * g' / f') = 1 := by
      have := hz.2.2 _ hU.1
      exact le_antisymm this.1 (not_lt.1 fun h => (this.2.1 h) hU)
    have hxz := hz.2.1 hU.1
    have e : T ^ M * g' = (T ^ M * g' / f') * f' := by field_simp
    calc u.v T ^ M * u.v g' = u.v (T ^ M * g') := by
          rw [u.mul _ (pow_mem hTu M) _ (hz.2.1 gz), toFun_pow hTu]
      _ = u.v f' := by rw [e, u.mul _ hxz _ (hz.2.1 fz), hx1, one_mul]
  · rintro ⟨w, hwV, -, hwt, hwr, heq⟩
    obtain ⟨y, hyV, cy⟩ := hwV.2.2
    obtain ⟨y', hy', -⟩ := C.cn.ex hsP.1 hu
    obtain ⟨w', -, hwr', -, -, hdom⟩ := cf.2.2.2.2.2.2.1 u hu
    obtain rfl := eq_of_isRestriction hwr hwr'
    have d1 : Dominates y' (y.map (i.restrictScalars vk.integer)) := hdom s hs.1 y y' ⟨hr.op.1 hyV, cy⟩ hy'
    have d2 : Dominates z y' := (C.cn.dom hsP.1 hQ hu hy' hz).2 hps
    refine ⟨hz.1, ⟨y, hyV, dominates_trans d2 d1⟩, f, g, hf, hg, ?_⟩
    obtain ⟨va, fz⟩ := toFun_eq_idealNorm_of_isRestriction L hwr hz.2 h₀ hd ha.1.1 hf
    obtain ⟨vb, gz⟩ := toFun_eq_idealNorm_of_isRestriction L hwr hz.2 h₀ hd hb.1.1 hg
    have pos : 0 < u.v f := va ▸ idealNorm_pos_of_isAdmissibleIdeal L ha.1 hwt
    have hTM : T ^ M * g ∈ z := mul_mem (pow_mem hTz M) gz
    have veq : u.v (T ^ M * g) = u.v f := by
      rw [u.mul _ (pow_mem hTu M) _ (hz.2.1 gz), toFun_pow hTu, vb, va, heq]
    obtain ⟨h, eh⟩ := hpW
    have pops := L.idls.pull_ops (W := B.variety) (I := idealMul (principalIdeal (T ^ M)) (pullbackIdeal i A.variety b)) (J := pullbackIdeal i A.variety a)
      B.F.var zl ⟨R₁, h₁, d₁⟩
    have pops2 := L.idls.pull_ops (W := B.variety) (I := principalIdeal (T ^ M)) (J := pullbackIdeal i A.variety b) B.F.var zl ⟨R₁, h₁, d₁⟩
    have eT : Submodule.span z (pullback B.variety (principalIdeal (T ^ M)) z) = Submodule.span z {T ^ M} := by
      rw [L.idls.pull_at B.F.var h₁ zl d₁]
      unfold principalIdeal Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
      rw [span_span, span_span_of_le d₁.1]
    have eW : Submodule.span z (pullback B.variety (levelIdeal i A.variety T M a b) z) = Submodule.span z {T ^ M * g} ⊔ Submodule.span z {f} := by
      unfold levelIdeal
      rw [pops.2.1, span_idealAdd le_rfl, pops2.1, span_idealMul le_rfl, eT, pullback_pullbackIdeal L hc h₁ zl d₁,
        pullback_pullbackIdeal L hc h₁ zl d₁, hf, hg]
      simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, span_span, span_mul_span, Set.singleton_mul_singleton]
    have p : IsPrincipalSubmodule z (Submodule.span z {T ^ M * g} ⊔ Submodule.span z {f}) := ⟨h, by rw [← eW]; erw [eh]; exact span_span⟩
    have hle := le_of_toFun_le hz.2 hTM fz rfl rfl p pos veq.le
    have hm : T ^ M * g ∈ Submodule.span z {f} := hle (subset_span rfl)
    obtain ⟨r, hr⟩ := mem_span_singleton.1 hm
    have hr' : (r : B.K) * f = T ^ M * g := hr
    have hf0 : f ≠ 0 := by rintro rfl; rw [toFun_zero hz.2] at pos; exact lt_irrefl _ pos
    have hx : T ^ M * g / f = r := by rw [← hr']; field_simp
    rw [hx]
    have vr : u.v r = 1 := by
      have h2 : u.v ((r : B.K) * f) = u.v f := by rw [hr']; exact veq
      rw [u.mul _ (hz.2.1 r.2) _ (hz.2.1 fz)] at h2
      exact mul_right_cancel₀ pos.ne' (h2.trans (one_mul _).symm)
    by_contra hn
    have := (hz.2.2 r r.2).2.2 hn
    rw [vr] at this
    exact lt_irrefl _ this

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PullbackIdeal
