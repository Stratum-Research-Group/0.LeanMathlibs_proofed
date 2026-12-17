import Foliation.Statement.RationalCharts
import Foliation.AllRanks.Local.Slicing.ValueGroupAndClosure
import Mathlib.Analysis.Normed.Field.Dense

universe u

namespace Foliation.AllRanks.Local.Assembly

open Curves.Local.Derivations Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

noncomputable abbrev closureOfAlgClosure (D : UniformizationData k Ω E) : IntermediateField k Ω := topologicalClosureField (relAlgClosure D.residueField)

theorem mem_relAlgClosure_iff (F : IntermediateField k Ω) (x : Ω) : x ∈ relAlgClosure F ↔ IsAlgebraic F x := by
  rw [relAlgClosure, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem KT_le_closureOfAlgClosure (D : UniformizationData k Ω E) : D.residueField ≤ closureOfAlgClosure D := fun x hx =>
  le_intermediateFieldClosure _ ((mem_relAlgClosure_iff _ _).2 (isAlgebraic_algebraMap (⟨x, hx⟩ : D.residueField)))

theorem rho_mem_closureOfAlgClosure (D : UniformizationData k Ω E) (a : D.A) : D.ρ a ∈ closureOfAlgClosure D :=
  KT_le_closureOfAlgClosure D (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)

noncomputable def rhoToClosure (D : UniformizationData k Ω E) : D.A →ₐ[k] closureOfAlgClosure D where
  toFun a := ⟨D.ρ a, rho_mem_closureOfAlgClosure D a⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)
  commutes' c := Subtype.ext (D.ρ.commutes c)

instance instIsUltrametricDistClosureOfAlgClosure (D : UniformizationData k Ω E) : IsUltrametricDist (closureOfAlgClosure D) :=
  ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x : Ω) y z⟩

noncomputable abbrev restrictToClosure (D : UniformizationData k Ω E) : UniformizationData k (closureOfAlgClosure D) E :=
  ⟨D.K, D.F, D.A, D.supportPrime, D.numBoundary, D.rootOrder, D.G, D.n, rhoToClosure D, D.monomials, D.positiveValues, D.divisorEquations⟩

theorem map_KT_restrictToClosure (D : UniformizationData k Ω E) : (restrictToClosure D).residueField.map (closureOfAlgClosure D).val = D.residueField := by
  unfold UniformizationData.residueField
  rw [IntermediateField.adjoin_map]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨rhoToClosure D a, ⟨a, rfl⟩, rfl⟩

theorem mem_KT_restrictToClosure (D : UniformizationData k Ω E) (x : closureOfAlgClosure D) : x ∈ (restrictToClosure D).residueField ↔ (x : Ω) ∈ D.residueField := by
  rw [← map_KT_restrictToClosure D]
  constructor
  · intro h; exact ⟨x, h, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    have : y = x := Subtype.ext hxy
    exact this ▸ hy

theorem divisibleValueGroup_restrictToClosure (D : UniformizationData k Ω E) : divisibleValueGroup (restrictToClosure D).residueField = divisibleValueGroup D.residueField := by
  unfold divisibleValueGroup
  congr 1
  ext r
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨(x : Ω), ⟨(mem_KT_restrictToClosure D x).1 hx, fun h => hx0 (Subtype.ext h)⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨⟨x, KT_le_closureOfAlgClosure D hx⟩, ⟨(mem_KT_restrictToClosure D _).2 hx, fun h => hx0 (congrArg Subtype.val h)⟩, rfl⟩

theorem completeSpace_closureOfAlgClosure (D : UniformizationData k Ω E) [CompleteSpace Ω] : CompleteSpace (closureOfAlgClosure D) :=
  (Subfield.isClosed_topologicalClosure (relAlgClosure D.residueField).toSubfield).completeSpace_coe

theorem isAlgClosed_closureOfAlgClosure [CharZero k] (D : UniformizationData k Ω E) [IsAlgClosed Ω] [CompleteSpace Ω]
    (hnt : ∃ a ∈ D.residueField, a ≠ 0 ∧ ‖a‖ ≠ 1) : IsAlgClosed (closureOfAlgClosure D) := by
  have := completeSpace_closureOfAlgClosure D
  have hx : ∃ x : closureOfAlgClosure D, 1 < ‖x‖ := by
    obtain ⟨a, ha, ha0, ha1⟩ := hnt
    rcases lt_or_gt_of_ne ha1 with h | h
    · refine ⟨⟨a⁻¹, KT_le_closureOfAlgClosure D (inv_mem ha)⟩, ?_⟩
      show 1 < ‖a⁻¹‖
      rw [norm_inv]; exact one_lt_inv₀ (norm_pos_iff.mpr ha0) |>.2 h
    · exact ⟨⟨a, KT_le_closureOfAlgClosure D ha⟩, h⟩
  let L : NontriviallyNormedField (closureOfAlgClosure D) := { (inferInstance : NormedField (closureOfAlgClosure D)) with non_trivial := hx }
  have : CharZero (closureOfAlgClosure D) := charZero_of_injective_algebraMap (algebraMap k (closureOfAlgClosure D)).injective
  have hac : IsAlgClosed (relAlgClosure D.residueField) :=
    (IsAlgClosure.isAlgClosed (R := D.residueField) (K := algebraicClosure D.residueField Ω) : IsAlgClosed (algebraicClosure D.residueField Ω))
  let _ : Algebra (relAlgClosure D.residueField) (closureOfAlgClosure D) := (IntermediateField.inclusion (le_intermediateFieldClosure (relAlgClosure D.residueField))).toRingHom.toAlgebra
  refine IsAlgClosed.of_denseRange (K := relAlgClosure D.residueField) (L := closureOfAlgClosure D) ?_
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨a, ha, hxa⟩ := mem_intermediateFieldClosure_iff.1 x.2 ε hε
  exact ⟨⟨a, ha⟩, by rw [dist_eq_norm]; exact hxa⟩

theorem dense_relAlgClosure_restrictToClosure (D : UniformizationData k Ω E) : Dense ((relAlgClosure (restrictToClosure D).residueField : IntermediateField k (closureOfAlgClosure D)) : Set (closureOfAlgClosure D)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨a, ha, hxa⟩ := mem_intermediateFieldClosure_iff.1 x.2 ε hε
  refine ⟨⟨a, le_intermediateFieldClosure _ ha⟩, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hxa
  · show (⟨a, le_intermediateFieldClosure _ ha⟩ : closureOfAlgClosure D) ∈ relAlgClosure (restrictToClosure D).residueField
    rw [mem_relAlgClosure_iff]
    let f : (restrictToClosure D).residueField →+* D.residueField :=
      { toFun := fun y => ⟨((y : closureOfAlgClosure D) : Ω), (mem_KT_restrictToClosure D _).1 y.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine IsAlgebraic.of_ringHom_of_comp_eq f (closureOfAlgClosure D).val.toRingHom ((mem_relAlgClosure_iff _ _).1 ha) ?_
      Subtype.val_injective (RingHom.ext fun _ => rfl)
    rintro ⟨y, hy⟩
    exact ⟨⟨⟨y, KT_le_closureOfAlgClosure D hy⟩, (mem_KT_restrictToClosure D _).2 hy⟩, rfl⟩

theorem KT_fg_of_A_fg {Ω₁ : Type u} [NormedField Ω₁] [IsUltrametricDist Ω₁] [Algebra k Ω₁] (D : UniformizationData k Ω₁ E)
    (h : D.A.FG) : D.residueField.FG := by
  classical
  have hft : Algebra.FiniteType k D.A := (Subalgebra.fg_iff_finiteType _).1 h
  obtain ⟨s, hs⟩ := hft.out
  refine ⟨s.image D.ρ, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  · unfold UniformizationData.residueField
    rw [IntermediateField.adjoin_le_iff]
    rintro x ⟨a, rfl⟩
    have ha : a ∈ Algebra.adjoin k (s : Set D.A) := hs ▸ Algebra.mem_top
    have h1 : D.ρ a ∈ (Algebra.adjoin k (s : Set D.A)).map D.ρ := ⟨a, ha, rfl⟩
    rw [AlgHom.map_adjoin] at h1
    rw [Finset.coe_image]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ h1

theorem isValid_restrictToClosure [CharZero k] {n ρ : ℕ} {D : UniformizationData k Ω E} (h : D.IsValidWithoutDensity n ρ) : (restrictToClosure D).IsValid n ρ := by
  have := h.algClosedΩ
  have := h.completeSpace
  have hnt : ∃ a ∈ (restrictToClosure D).residueField, a ≠ 0 ∧ ‖a‖ ≠ 1 := by
    obtain ⟨a, ha, ha0, ha1⟩ := h.exists_norm_ne_one
    exact ⟨⟨a, KT_le_closureOfAlgClosure D ha⟩, (mem_KT_restrictToClosure D _).2 ha, fun h0 => ha0 (congrArg Subtype.val h0), ha1⟩
  have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k (closureOfAlgClosure D) c‖ = 1 := fun c hc => h.norm_algebraMap_eq_one c hc
  refine ⟨⟨⟨h.isAlgClosed, h.isAlgebraic, h.K_fg, h.trdeg_eq, h.finrank_F, h.F_lie_closed, h.A_subset_K, h.A_fg, h.K_eq_fractions, h.A_isIntegrallyClosed,
    h.supportPrime_isPrime, h.isWeakKummerData, h.isNormalized, ?_, fun a => h.norm_le_one a, htriv, hnt, isAlgClosed_closureOfAlgClosure D h.exists_norm_ne_one, completeSpace_closureOfAlgClosure D,
    h.monomials_not_mem_supportPrime, fun γ hγ => ?_, h.divisorEquations_mem_supportPrime⟩, h.isFreeStronglyGoodAfterKummer⟩,
    ⟨KT_fg_of_A_fg _ h.A_fg, htriv, hnt, isAlgClosed_closureOfAlgClosure D h.exists_norm_ne_one, completeSpace_closureOfAlgClosure D, dense_relAlgClosure_restrictToClosure D⟩⟩
  · ext a
    rw [← h.ker_ρ, RingHom.mem_ker, RingHom.mem_ker]
    exact ⟨fun h0 => congrArg Subtype.val h0, fun h0 => Subtype.ext h0⟩
  · rw [divisibleValueGroup_restrictToClosure]; exact h.positiveValues_mem_divisibleValueGroup γ hγ

theorem conv_restrictToClosure {D : UniformizationData k Ω E} (h : D.StandingConventions) : (restrictToClosure D).StandingConventions := h

noncomputable abbrev chartOfClosure {D : UniformizationData k Ω E} (C : RationalChart (restrictToClosure D)) : RationalChart D :=
  ⟨C.κ, C.d, C.transcendenceBasis, C.R, C.r, C.c, C.monomialParam, C.boundaryParam, C.u, (closureOfAlgClosure D).val.comp C.toAmbient, C.chartRootOrder, C.x, C.monomialExponent, C.boundaryExponent, C.y, C.center, C.radiusExponent,
    C.numCenterParams, C.centerParam, C.centerPoly⟩

theorem epsExtended_chartOfClosure {D : UniformizationData k Ω E} (C : RationalChart (restrictToClosure D)) (z : E) : (chartOfClosure C).epsExtended z = ((C.epsExtended z : closureOfAlgClosure D) : Ω) := by
  unfold RationalChart.epsExtended
  by_cases hz : z ∈ C.R
  · rw [dif_pos hz, dif_pos hz]; rfl
  · rw [dif_neg hz, dif_neg hz]; rfl

theorem vars_chartOfClosure {D : UniformizationData k Ω E} (C : RationalChart (restrictToClosure D)) : (chartOfClosure C).vars = C.vars := by
  funext v; rcases v with i | i | p <;> rfl

theorem bdy_chartOfClosure {D : UniformizationData k Ω E} (C : RationalChart (restrictToClosure D)) : (chartOfClosure C).boundary = C.boundary := by
  funext v; rcases v with i | i <;> rfl

theorem isOfRationalType_chartOfClosure {D : UniformizationData k Ω E} {C : RationalChart (restrictToClosure D)} (h : C.IsOfRationalType) : (chartOfClosure C).IsOfRationalType := by
  obtain ⟨hc, hA, hB, hQ, hS⟩ := h
  refine ⟨⟨hc.transcendenceBasis_mem, hc.transcendenceBasis_algebraicIndependent, hc.κ_fin, by rw [vars_chartOfClosure]; exact hc.isHenselizationAtOrigin, hc.trdeg_eq, ?_, ?_, hc.A_subset_R, hc.n_mem, fun z => hc.norm_toAmbient_le_one z,
    fun z => hc.not_isUnit_iff_norm_toAmbient_lt_one z, fun a ha => congrArg Subtype.val (hc.toAmbient_A a ha)⟩, ?_, hB, hQ, hS⟩
  · rw [← divisibleValueGroup_restrictToClosure]; exact hc.r_eq_finrank_divisibleValueGroup
  · intro a ha ha1
    obtain ⟨Q, hQ0, hQc, hQn⟩ := hc.residue_isAlgebraic ⟨a, KT_le_closureOfAlgClosure D ha⟩ ((mem_KT_restrictToClosure D _).2 ha) ha1
    refine ⟨Q, hQ0, hQc, ?_⟩
    have e : Q.sum (fun i q => (chartOfClosure C).epsExtended q * a ^ i) =
        ((Q.sum (fun i q => C.epsExtended q * (⟨a, KT_le_closureOfAlgClosure D ha⟩ : closureOfAlgClosure D) ^ i) : closureOfAlgClosure D) : Ω) := by
      simp only [Polynomial.sum_def, epsExtended_chartOfClosure]
      push_cast
      rfl
    rw [e]; exact hQn
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hA
    refine ⟨h1, h2, h3, fun i h0 => h4 i (Subtype.ext h0), fun i => ?_, h6, h7, h8, h9, h10⟩
    rw [← divisibleValueGroup_restrictToClosure]; exact h5 i

theorem rLn_completeAlgClosed_of_denseAmbient : RationalChartsAmbientChange.{u} := by
  intro n ρ hRL k Ω E _ _ _ _ _ _ _ D hD hconv
  obtain ⟨C, hC, hG⟩ := hRL k (closureOfAlgClosure D) E (restrictToClosure D) (isValid_restrictToClosure hD) (conv_restrictToClosure hconv)
  exact ⟨chartOfClosure C, isOfRationalType_chartOfClosure hC, by unfold RationalChart.IsFreeStronglyGood; rw [bdy_chartOfClosure]; exact hG⟩

end Foliation.AllRanks.Local.Assembly
