import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorOpen
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace TorsorChart

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}
open Classical

theorem eq_zero_of_sum_homogeneous_eq_zero (G : TorusGrading k K j) (u : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K) (hc : ∀ d, c d ∈ G.pc d)
    (hs : ∑ d ∈ u, c d = 0) : ∀ d ∈ u, c d = 0 := by
  intro d hd
  have e : c d = -∑ d' ∈ u.erase d, c d' := by
    rw [← Finset.add_sum_erase u c hd] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hnot : d ∉ ((u.erase d : Finset _) : Set (Fin j → ℤ)) := by simp
  have hdis := G.indep.disjoint_biSup hnot
  have h2 : c d ∈ ⨆ i ∈ ((u.erase d : Finset _) : Set (Fin j → ℤ)), G.pc i := by
    rw [e]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun d' hd' => ?_))
    exact (le_biSup G.pc (show d' ∈ ((u.erase d : Finset _) : Set (Fin j → ℤ)) from hd')) (hc d')
  exact (Submodule.disjoint_def.1 hdis) _ (hc d) h2

theorem piece_eq_of_le (G1 G2 : TorusGrading k K j) (h : ∀ m, G1.pc m ≤ G2.pc m) : G1.pc = G2.pc := by
  funext m
  refine le_antisymm (h m) ?_
  intro x hx
  obtain ⟨a, ha, b, hb, hb0, hxab⟩ := G1.frac x
  obtain ⟨fa, hfa, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 ha
  obtain ⟨fb, hfb, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hb
  have hxb : x * (fb.sum fun _ y => y) = fa.sum fun _ y => y := by
    rw [hxab]; exact div_mul_cancel₀ _ hb0
  obtain ⟨n, hn⟩ : ∃ n, fb n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hb0
    have : fb = 0 := by ext n; exact hcon n
    rw [this]; simp
  set u := fb.support.image (· + m) ∪ fa.support with hu
  let c : (Fin j → ℤ) → K := fun d => x * fb (d - m) - fa d
  have hc : ∀ d, c d ∈ G2.pc d := by
    intro d
    refine Submodule.sub_mem _ ?_ (h d (hfa d))
    have := G2.mul m (d - m) x (fb (d - m)) hx (h _ (hfb _))
    rwa [add_sub_cancel] at this
  have hs : ∑ d ∈ u, c d = 0 := by
    simp only [c, Finset.sum_sub_distrib]
    have h1 : ∑ d ∈ u, fa d = fa.sum fun _ y => y := by
      rw [Finsupp.sum]; symm
      refine Finset.sum_subset Finset.subset_union_right (fun d _ hd => ?_)
      simpa using hd
    have h2 : ∑ d ∈ u, x * fb (d - m) = x * (fb.sum fun _ y => y) := by
      rw [Finsupp.sum, Finset.mul_sum]
      have h3 : ∑ d ∈ u, x * fb (d - m) = ∑ d ∈ fb.support.image (· + m), x * fb (d - m) := by
        symm
        refine Finset.sum_subset Finset.subset_union_left (fun d _ hd => ?_)
        have : fb (d - m) = 0 := by
          by_contra h0
          apply hd
          exact Finset.mem_image.2 ⟨d - m, Finsupp.mem_support_iff.2 h0, sub_add_cancel d m⟩
        rw [this, mul_zero]
      rw [h3, Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
      simp
    rw [h1, h2, hxb, sub_self]
  have hmem : n + m ∈ u := Finset.mem_union_left _ (Finset.mem_image.2 ⟨n, Finsupp.mem_support_iff.2 hn, rfl⟩)
  have h0 := eq_zero_of_sum_homogeneous_eq_zero G2 u c hc hs (n + m) hmem
  simp only [c, add_sub_cancel_right] at h0
  have hx' : x = fa (n + m) * (fb n)⁻¹ := by
    rw [← sub_eq_zero.1 h0]; field_simp
  have := G1.mul (n + m) (-n) _ _ (hfa (n + m)) (G1.inv n _ (hfb n))
  rw [hx']
  have e : n + m + -n = m := by abel
  rwa [e] at this

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_singleton_eq_of_div_mem {R : Subalgebra k K} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : a / b ∈ R)
    (h2 : b / a ∈ R) : spanIn R {a} = spanIn R {b} := by
  have key : ∀ {x y : K}, y ≠ 0 → x / y ∈ R → spanIn R {x} ⊆ spanIn R {y} := by
    intro x y hy hxy
    have hx : x = (⟨x / y, hxy⟩ : R) • y := by
      show x = x / y * y; rw [div_mul_cancel₀ _ hy]
    show (Submodule.span R {x} : Set K) ⊆ Submodule.span R {y}
    rw [SetLike.coe_subset_coe, Submodule.span_le, Set.singleton_subset_iff, hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  exact Set.Subset.antisymm (key hb h1) (key ha h2)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isOpenSubspace_self (hv : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hv.pt hW hR⟩

theorem boundaryIdeal_generator_ne_zero (hv : VarietyProperties k) (hI : IdealSheafProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ F.X)
    {g : K} (hg : F.π R₀ = spanIn R₀ {g}) : g ≠ 0 := by
  intro hg0
  obtain ⟨-, -, T', -, ⟨f, hfT, hf0⟩, hT'⟩ := hI.at_pt (isOpenSubspace_self hv F.var) F.idl hR₀
  have hf : f ∈ F.π R₀ := by rw [hT']; exact Submodule.subset_span hfT
  rw [hg, hg0] at hf
  have hf' : f ∈ Submodule.span R₀ ({0} : Set K) := hf
  rw [Submodule.span_zero_singleton] at hf'
  exact hf0 ((Submodule.mem_bot _).1 hf')

theorem torsorHypotheses_space (hv : VarietyProperties k) (hm : ModelProperties k) (hI : IdealSheafProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {r : ℕ} (hr : 0 < r)
    (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F F.X F.X F.π unitIdeal r := by
  have hπR : ∀ R ∈ F.X, F.π R ⊆ R := fun R hR => (hI.at_pt (isOpenSubspace_self hv F.var) F.idl hR).1
  refine RadiusTorsorGenerator.radiusTorsorHypotheses_of_generator hI F (hm.self F).1 (isOpenSubspace_self hv F.var) ⟨⊤, hv.top F.var⟩ F.inv hr F.idl F.πinv
    (fun R hR => ?_)
  obtain ⟨g, hg⟩ := hPr R hR
  have hp := hI.pull_self F.var F.idl hR
  have hgm : g ∈ F.π R := by rw [hg]; exact Submodule.subset_span rfl
  exact ⟨hπR R hR, hp ▸ hπR R hR, g, boundaryIdeal_generator_ne_zero hv hI F hR hg, hπR R hR hgm, hg, by rw [hp, hg]⟩

theorem exists_generator_frameBoundaryIdeal_of_mem_normalizedBlowup (hb : ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {J : IdealSheaf k K}
    (hJ : F.IsAdmissibleIdeal F.X J) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) {R : Subalgebra k K} (hR : R ∈ normalizedBlowup F.X J) :
    frameBoundaryIdeal F R ⊆ R ∧ pullback F.X F.π R ⊆ R ∧ ∃ g, g ≠ 0 ∧ g ∈ R ∧ frameBoundaryIdeal F R = spanIn R {g} ∧
      pullback F.X F.π R ⊆ spanIn R {g} := by
  obtain ⟨hW₁var, hW₁mod, -, -⟩ := hN.var F.var hJ.1
  have hπR : ∀ R ∈ F.X, F.π R ⊆ R := fun R hR => (hI.at_pt (isOpenSubspace_self hv F.var) F.idl hR).1
  obtain ⟨R₀, hR₀, hd⟩ := hW₁mod.1 R hR
  obtain ⟨g, hg⟩ := hPr R₀ hR₀
  obtain ⟨A, -, hRA, -⟩ := hv.pt hW₁var hR
  have hloc : IsLocalSubalgebra R := (hb.spec_iff.1 hRA).1
  have heq : pullback F.X F.π R = spanIn R {g} := by
    rw [hI.pull_at F.var hR₀ hloc hd, hg, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd.1]
  have hle : pullback F.X F.π R ⊆ R := RadiusTorsor.pullback_subset_of_forall hπR R
  have hgm : g ∈ pullback F.X F.π R := by rw [heq]; exact Submodule.subset_span rfl
  exact ⟨hle, hle, g, boundaryIdeal_generator_ne_zero hv hI F hR₀ hg, hle hgm, heq, heq.le⟩

theorem torsorHypotheses_of_isOpenSubspace_normalizedBlowup (hb : ChartAxioms k) (hv : VarietyProperties k) (hm : ModelProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j)
    {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) {V : PointSpace k K}
    (hVo : IsOpenSubspace V (normalizedBlowup F.X J)) (hVne : V.Nonempty) (hVinv : F.G.IsCoveredByHomogeneousCharts V) {r : ℕ} (hr : 0 < r) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F (normalizedBlowup F.X J) V (frameBoundaryIdeal F) unitIdeal r := by
  obtain ⟨hW₁var, hW₁mod, -, hW₁inv⟩ := hN.var F.var hJ.1
  have hpI := hI.pull_idl F.var (isOpenSubspace_self hv hW₁var) hW₁mod.1 F.idl
  exact RadiusTorsorGenerator.radiusTorsorHypotheses_of_generator hI F (hm.isModel_blowup (hm.self F).1 hJ) hVo hVne hVinv hr (RadiusTorsorGenerator.isCoherentIdeal_mono hVo.1 hpI.1)
    (RadiusTorsorGenerator.isHomogeneousIdeal_mono hVo.1 (hpI.2.2 F.G F.inv (hW₁inv F.G F.inv hJ.2.1) F.πinv))
    (fun R hR => exists_generator_frameBoundaryIdeal_of_mem_normalizedBlowup hb hv hI hN F hJ hPr (hVo.1 hR))

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem zpow_mem_piece {j : ℕ} (G : TorusGrading k K j) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) (n : ℤ) :
    x ^ n ∈ G.pc (n • l) := by
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hn : n = 0
    · subst hn; simpa using G.one
    · rw [zero_zpow n hn]; exact Submodule.zero_mem _
  induction n using Int.induction_on with
  | zero => simpa using G.one
  | succ n ih =>
    rw [zpow_add_one₀ hx0, add_smul, one_smul]; exact G.mul _ _ _ _ ih hx
  | pred n ih =>
    rw [zpow_sub_one₀ hx0, sub_smul, one_smul, sub_eq_add_neg]
    exact G.mul _ _ _ _ ih (G.inv _ _ hx)

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K]

theorem grading_piece_eq_of_isTorsorOf {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V' : PointSpace k K} {N D : IdealSheaf k K} {r : ℕ} {T : K'}
    {F₂ : EquivariantBoundaryVariety k K' (j + 1)} (h : IsRadiusTorsorFrame F V' N D r T F₂) : F₂.G.pc = extendedGradingPiece F.G T := by
  obtain ⟨hT, hTK, -, -, -, hup, hTd, -⟩ := h
  obtain ⟨G', hG'⟩ := toricExtensionGradingExists k K j F.G K' T hT hTK
  rw [← hG']
  refine (piece_eq_of_le G' F₂.G (fun m x hx => ?_)).symm
  rw [hG'] at hx
  obtain ⟨y, hy, rfl⟩ := (CubeExtension.mem_extendedGradingPiece F.G T).1 hx
  have h1 := zpow_mem_piece F₂.G hTd (m (Fin.last j))
  have h2 := hup _ _ hy
  have h3 := F₂.G.mul _ _ _ _ h1 h2
  have hm : (m (Fin.last j)) • (Fin.snoc (0 : Fin j → ℤ) (1 : ℤ) : Fin (j + 1) → ℤ) +
      Fin.snoc (Fin.init m) 0 = m := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp [Fin.init]
  rwa [hm] at h3

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K]

theorem exists_homogeneousChart_genOn_of_mem_space (hb : ChartAxioms k) (hgr : GradingProperties k) (hI : IdealSheafProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {J : IdealSheaf k K}
    (hJ : F.IsAdmissibleIdeal F.X J) {r : ℕ} (hHX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F F.X F.X F.π unitIdeal r) :
    ∀ R₀ ∈ F.X, ∃ (A : Subalgebra k K) (n₁ n₂ : K) (S : Set K),
      IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ ∧ R₀ ∈ spec A ∧ S.Finite ∧ IsGeneratedOn A J S ∧ (∀ s ∈ S, IsHomogeneous F.G s) ∧
      (∀ s ∈ S, s ≠ 0) ∧ S.Nonempty := by
  intro R₀ hR₀
  obtain ⟨A, n₁, n₂, hD, hRA⟩ := RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (k := k) hb hgr K j F F.X F.X F.π unitIdeal r hHX R₀ hR₀
  obtain ⟨S, hSf, hSg, hSh, hS0, hSne⟩ := hI.inv_fin hJ.1 hJ.2.1 hD.1 hD.2.1 hD.2.2.1
  exact ⟨A, n₁, n₂, S, hD, hRA, hSf, hSg, hSh, hS0, hSne⟩

theorem comapBase_mem_spec_of_mem_spec_torsorChart (hb : ChartAxioms k) (hk : KrullDomainProperty k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {N D : IdealSheaf k K}
    {r : ℕ} (hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' N D r) {T : K'} (hT : Transcendental K T)
    (hTK : IntermediateField.adjoin K {T} = ⊤) {A : Subalgebra k K} {n₁ n₂ : K}
    (hD : IsRadiusTorsorChartData F.G V' N D A n₁ n₂) {R' : Subalgebra k K'} (hR' : R' ∈ spec (radiusTorsorChart A n₁ n₂ r T)) :
    comapBase (K := K) R' ∈ spec A :=
  radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty (k := k) hb hk K j F W V' N D r hH K' T hT hTK R' ⟨A, n₁, n₂, hD, hR'⟩ A n₁ n₂ hD hR'

theorem genOn_torsorChart_pullToExtension (hb : ChartAxioms k) (hv : VarietyProperties k) (hk : KrullDomainProperty k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {r : ℕ}
    (hHX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F F.X F.X F.π unitIdeal r) {T : K'} (hT : Transcendental K T)
    (hTK : IntermediateField.adjoin K {T} = ⊤) {A : Subalgebra k K} {n₁ n₂ : K}
    (hD : IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂) {J : IdealSheaf k K} {S : Set K} (hSg : IsGeneratedOn A J S) :
    IsGeneratedOn (radiusTorsorChart A n₁ n₂ r T) (pullToExtension F.X J) (algebraMap K K' '' S) := by
  refine ⟨?_, fun R'' hR'' => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; exact RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A n₁ n₂ r T ⟨f, hSg.1 hf, rfl⟩
  · have hRA := comapBase_mem_spec_of_mem_spec_torsorChart hb hk hHX hT hTK hD hR''
    have hRX := hD.2.2.1 hRA
    have hloc : IsLocalSubalgebra (comapBase (K := K) R'') := (hb.spec_iff.1 hRA).1
    exact ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hRX (RadiusTorsor.dominates_refl _)
      (fun R₃ hR₃ hd₃ => hv.dom_eq F.var hR₃ hRX hloc hd₃ (RadiusTorsor.dominates_refl _)) (hSg.2 _ hRA)

theorem exists_torsorChart_genOn_of_mem_torsor (hb : ChartAxioms k) (hgr : GradingProperties k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hI : IdealSheafProperties k) {j : ℕ}
    (F : EquivariantBoundaryVariety k K j) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {r : ℕ} (hHX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F F.X F.X F.π unitIdeal r) {T : K'}
    (hT : Transcendental K T) (hTK : IntermediateField.adjoin K {T} = ⊤) :
    ∀ R' ∈ radiusTorsorOfIdeals F.G F.X F.π unitIdeal r T, ∃ (A : Subalgebra k K) (n₁ n₂ : K) (S : Set K),
      IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ ∧ R' ∈ spec (radiusTorsorChart A n₁ n₂ r T) ∧ S.Finite ∧ IsGeneratedOn A J S ∧
      (∀ s ∈ S, IsHomogeneous F.G s) ∧ (∀ s ∈ S, s ≠ 0) ∧ S.Nonempty := by
  rintro R' ⟨A₁, p₁, p₂, hD₁, hR₁s⟩
  have hR₀ := comapBase_mem_spec_of_mem_spec_torsorChart hb hk hHX hT hTK hD₁ hR₁s
  obtain ⟨A₀, n₁, n₂, S, hD₀, hR₀A, hS⟩ := exists_homogeneousChart_genOn_of_mem_space hb hgr hI F hJ hHX _ (hD₁.2.2.1 hR₀)
  exact ⟨A₀, n₁, n₂, S, hD₀, LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hHX hT hTK hD₁ hD₀ hR₁s hR₀A, hS⟩

theorem isChart_torsorChart (hb : ChartAxioms k) (hnf : NormalizationFinite k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {N D : IdealSheaf k K}
    {r : ℕ} (hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' N D r) {T : K'} (hTK : IntermediateField.adjoin K {T} = ⊤)
    {A : Subalgebra k K} {m₁ m₂ : K} (hD : IsRadiusTorsorChartData F.G V' N D A m₁ m₂) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (radiusTorsorChart A m₁ m₂ r T) ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₁ / m₂ ∈ A := by
  obtain ⟨-, -, -, -, hr, -, -, -, -, hND, hMono⟩ := id hH
  obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
  have hq : m₁ / m₂ ∈ A := hb.mem_local.2 (fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1)
  exact ⟨RadiusTorsor.isNormalAffineChart_radiusTorsorChart hnf hD.1 h₁ h₂ hr hq hTK, h₁, h₂, hq⟩

theorem isUnitIn_torsorUnit {A : Subalgebra k K} {m₁ m₂ : K} {r : ℕ} {T : K'} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0)
    (hT : Transcendental K T) {R' : Subalgebra k K'} (hR' : R' ∈ spec (radiusTorsorChart A m₁ m₂ r T)) :
    IsUnitIn R' (radiusTorsorUnit m₁ m₂ r T) := by
  have hle := RadiusTorsor.le_of_mem_spec hR'
  obtain ⟨hu, hui⟩ := RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T
  exact ⟨hle hu, RadiusTorsor.radiusTorsorUnit_ne_zero h₁ h₂ (RadiusTorsor.ne_zero_of_transcendental hT), hle hui⟩

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem algebraMap_mem_spanIn_image_of_le_comapBase {R₀ : Subalgebra k K} {R' : Subalgebra k K'} (hle : R₀ ≤ comapBase (K := K) R') {S : Set K} {x : K}
    (hx : x ∈ spanIn R₀ S) : algebraMap K K' x ∈ spanIn R' (algebraMap K K' '' S) := by
  have hx' : x ∈ Submodule.span R₀ S := hx
  clear hx
  show algebraMap K K' x ∈ Submodule.span R' (algebraMap K K' '' S)
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have ha : algebraMap K K' (a : K) ∈ R' := hle a.2
    have e : algebraMap K K' (a • y) = (⟨_, ha⟩ : R') • algebraMap K K' y := by
      show algebraMap K K' ((a : K) * y) = algebraMap K K' (a : K) * algebraMap K K' y
      rw [map_mul]
    rw [e]; exact Submodule.smul_mem _ _ hy

theorem dominates_comapBase {R' R₂ : Subalgebra k K'} (h : Dominates R' R₂) :
    Dominates (comapBase (K := K) R') (comapBase (K := K) R₂) := by
  refine ⟨RadiusTorsor.comapBase_mono h.1, fun x hx => ?_⟩
  obtain ⟨hxR, hxU⟩ := hx
  have h2 : algebraMap K K' x ∈ nonUnitsIn R₂ := ⟨hxR, fun hU => hxU (RadiusTorsor.isUnitIn_comapBase_iff.2 hU)⟩
  obtain ⟨h3, h4⟩ := h.2 h2
  exact ⟨h3, fun hU => h4 (RadiusTorsor.isUnitIn_comapBase_iff.1 hU)⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_singleton_subset_rad_of_pow_mem {R : Subalgebra k K} {a : K} {I : Set K} (ha : a ∈ R) (N : ℕ) (hN : a ^ N ∈ spanIn R I) :
    spanIn R {a} ⊆ radicalIn R I := by
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (show x ∈ Submodule.span R {a} from hx)
  refine ⟨R.mul_mem c.2 ha, N, ?_⟩
  have e : ((c • a : K)) ^ N = (c ^ N : R) • a ^ N := by
    show ((c : K) * a) ^ N = ((c ^ N : R) : K) * a ^ N
    rw [mul_pow, SubmonoidClass.coe_pow]
  rw [e]; exact Submodule.smul_mem _ _ hN

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem spanIn_mul_isUnitIn {R : Subalgebra k K} {x v : K} (hx : x ≠ 0) (hv : IsUnitIn R v) :
    spanIn R {x * v} = spanIn R {x} := by
  refine spanIn_singleton_eq_of_div_mem (mul_ne_zero hx hv.2.1) hx ?_ ?_
  · rw [mul_div_cancel_left₀ _ hx]; exact hv.1
  · rw [div_mul_cancel_left₀ hx]; exact hv.2.2

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_pow {R : Subalgebra k K} (hnorm : ∀ x : K, IsIntegral R x → x ∈ R) {x : K} {n : ℕ} (hn : 0 < n)
    (h : IsUnitIn R (x ^ n)) : IsUnitIn R x := by
  refine ⟨hnorm x (IsIntegral.of_pow hn ?_), fun hx => h.2.1 (by rw [hx, zero_pow hn.ne']),
    hnorm x⁻¹ (IsIntegral.of_pow hn ?_)⟩
  · exact (isIntegral_algebraMap : IsIntegral R (algebraMap R K ⟨x ^ n, h.1⟩))
  · rw [inv_pow]
    exact (isIntegral_algebraMap : IsIntegral R (algebraMap R K ⟨(x ^ n)⁻¹, h.2.2⟩))

theorem toFun_inv_of_isUnitIn (w : LocalSeminorm k K) {x : K} (hx : IsUnitIn w.R x) : w.v x⁻¹ = (w.v x)⁻¹ := by
  have h := w.mul x hx.1 x⁻¹ hx.2.2
  rw [mul_inv_cancel₀ hx.2.1, w.one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem toFun_eq_one_of_isCentredAt_of_isUnitIn {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {f : K} (hf : IsUnitIn R f) : w.v f = 1 :=
  le_antisymm (hc.2 f hf.1).1 (not_lt.1 (fun h => ((hc.2 f hf.1).2.1 h) hf))

end
end TorsorChart
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
