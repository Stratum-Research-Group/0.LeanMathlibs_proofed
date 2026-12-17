import Foliation.AllRanks.Local.Uniformization.EveryValuation
import Foliation.Curves.LocalToGlobal.PointValuation

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open IsLocalRing Statement.RationalCharts Curves.Local.Derivations Desingularization.LogRegularModels Compat.Torification Local.Uniformization

theorem expNegWithTop_negLog {t : ℝ} (ht : 0 ≤ t) : expNegWithTop (Curves.LocalToGlobal.negLog t) = t := by
  classical
  by_cases h0 : t = 0
  · simp [Curves.LocalToGlobal.negLog, h0, expNegWithTop_top]
  · simp only [Curves.LocalToGlobal.negLog, h0, if_false, expNegWithTop_coe, neg_neg]
    exact Real.exp_log (lt_of_le_of_ne ht (Ne.symm h0))

theorem fg_adjoin_range_algHom {k E Ω : Type u} [Field k] [Field E] [Algebra k E] [Field Ω] [Algebra k Ω]
    {A : Subalgebra k E} (hA : A.FG) (ρ : A →ₐ[k] Ω) : (IntermediateField.adjoin k (Set.range ρ)).FG := by
  classical
  obtain ⟨s, hs⟩ := (Subalgebra.fg_top A).2 hA
  refine ⟨s.image ρ, le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)⟩
  · intro z hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
    exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have h1 : ρ x ∈ (Algebra.adjoin k (s : Set A)).map ρ := ⟨_, hs ▸ trivial, rfl⟩
    rw [AlgHom.map_adjoin, ← Finset.coe_image] at h1
    exact IntermediateField.algebra_adjoin_le_adjoin k _ h1

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E] {K : IntermediateField k E}

theorem seminorm_algebraMap_eq_one (w : SeminormPoint k K) (c : k) (hc : c ≠ 0) : w.v (algebraMap k K c) = 1 := by
  have h1 := w.triv c
  have h2 := w.triv c⁻¹
  have e := w.mul _ (w.R.algebraMap_mem c) _ (w.R.algebraMap_mem c⁻¹)
  rw [← map_mul, mul_inv_cancel₀ hc, map_one, w.one] at e
  nlinarith [w.nonneg (algebraMap k K c), w.nonneg (algebraMap k K c⁻¹)]

set_option maxHeartbeats 1000000 in
theorem exists_place_of_point (w : SeminormPoint k K) {AK : Subalgebra k K} (hA : IsAffineChart AK) (hR : w.R ∈ spec AK)
    (hnt : ∃ f ∈ w.R, 0 < w.v f ∧ w.v f < 1) :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra k Ω) (ρ : Statement.mapToExtension K AK →ₐ[k] Ω),
      (∀ (a : Statement.mapToExtension K AK) (h : (a : E) ∈ K), ‖ρ a‖ = w.v ⟨a, h⟩) ∧
      (∀ (a : Statement.mapToExtension K AK) (h : (a : E) ∈ K), ρ a = 0 ↔ ¬ IsUnitIn w.R ⟨a, h⟩) ∧
      IsCompletedAlgClosureSetup (IntermediateField.adjoin k (Set.range ρ)) := by
  classical
  haveI := Curves.LocalToGlobal.pt_isLocalRing w
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  obtain ⟨-, hlo⟩ := hB.spec_iff.1 hR
  have hAR : AK ≤ w.R := hlo.1
  let κ := ResidueField w.R
  let res : w.R →ₐ[k] κ := IsScalarTower.toAlgHom k w.R κ
  obtain ⟨ν, hν⟩ : ∃ ν : AddValuation κ (WithTop ℝ), ∀ x : w.R, ν (res x) = Curves.LocalToGlobal.negLog (w.v x) :=
    ⟨Curves.LocalToGlobal.residueNegLogAddValuation w, fun x => Curves.LocalToGlobal.residueNegLogAddValuation_residue w x⟩
  obtain ⟨f, hfR, hf0, hf1⟩ := hnt
  have hnt' : ∃ y : κ, y ≠ 0 ∧ ν y ≠ 0 := by
    refine ⟨res ⟨f, hfR⟩, fun h => ?_, ?_⟩
    · have := hν ⟨f, hfR⟩
      rw [h, AddValuation.map_zero] at this
      exact hf0.ne' (Curves.LocalToGlobal.negLog_eq_top.1 this.symm)
    · rw [hν]
      simp only [Curves.LocalToGlobal.negLog, hf0.ne', if_false]
      intro h
      have h' : -Real.log (w.v f) = 0 := by exact_mod_cast h
      have : Real.log (w.v f) = 0 := by linarith
      rcases Real.log_eq_zero.1 this with h0 | h0 | h0 <;> linarith
  haveI : Fact (∃ y : κ, y ≠ 0 ∧ ν y ≠ 0) := ⟨hnt'⟩
  haveI : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  letI : Algebra k (CompletedAlgClosure ν) := RingHom.toAlgebra ((toCompletedAlgClosure ν).comp (algebraMap k κ))
  let ι : κ →ₐ[k] CompletedAlgClosure ν := { toCompletedAlgClosure ν with commutes' := fun _ => rfl }
  have hnorm : ∀ y : κ, ‖ι y‖ = expNegWithTop (ν y) := fun y => norm_toCompletedAlgClosure ν y
  let ρ : Statement.mapToExtension K AK →ₐ[k] CompletedAlgClosure ν := (ι.comp res).comp (inclusionToOverring hAR)
  have hρ : ∀ a : Statement.mapToExtension K AK, ρ a = ι (res (inclusionToOverring hAR a)) := fun _ => rfl
  have hnormρ : ∀ (a : Statement.mapToExtension K AK) (h : (a : E) ∈ K), ‖ρ a‖ = w.v ⟨a, h⟩ := by
    intro a h
    rw [hρ, hnorm, hν, expNegWithTop_negLog (w.nonneg _)]
    congr 1
    exact Subtype.ext (inclusionToOverring_coe hAR a)
  have hres0 : ∀ x : w.R, res x = 0 ↔ ¬ IsUnitIn w.R x := fun x => by
    rw [← Curves.LocalToGlobal.isUnit_iff_isUnitIn]
    exact (residue_eq_zero_iff x).trans Iff.rfl
  have hker : ∀ (a : Statement.mapToExtension K AK) (h : (a : E) ∈ K), ρ a = 0 ↔ ¬ IsUnitIn w.R ⟨a, h⟩ := by
    intro a h
    rw [hρ, map_eq_zero_iff ι ι.toRingHom.injective, hres0]
    have : ((inclusionToOverring hAR a : w.R) : K) = ⟨a, h⟩ := Subtype.ext (inclusionToOverring_coe hAR a)
    rw [this]

  have hmem : ∀ y : κ, ι y ∈ IntermediateField.adjoin k (Set.range ρ) := by
    intro y
    obtain ⟨x, rfl⟩ : ∃ x, res x = y := residue_surjective y
    obtain ⟨a, ha, b, hb, hu, e⟩ := hlo.2 x x.2
    let a' : Statement.mapToExtension K AK := ⟨(a : E), a, ha, rfl⟩
    let b' : Statement.mapToExtension K AK := ⟨(b : E), b, hb, rfl⟩
    have ea : inclusionToOverring hAR a' = ⟨a, hAR ha⟩ := inclusionToOverring_mk hAR a ha
    have eb : inclusionToOverring hAR b' = ⟨b, hAR hb⟩ := inclusionToOverring_mk hAR b hb
    have hb0 : res ⟨b, hAR hb⟩ ≠ 0 := fun h => (hres0 _).1 h hu
    have hx : res x * res ⟨b, hAR hb⟩ = res ⟨a, hAR ha⟩ := by
      rw [← map_mul]
      congr 1
      exact Subtype.ext (by show (x : K) * b = a; rw [e, div_mul_cancel₀ _ hu.2.1])
    have e1 : ρ a' = ι (res ⟨a, hAR ha⟩) := (hρ a').trans (congrArg (fun z => ι (res z)) ea)
    have e2 : ρ b' = ι (res ⟨b, hAR hb⟩) := (hρ b').trans (congrArg (fun z => ι (res z)) eb)
    have hιb : ι (res ⟨b, hAR hb⟩) ≠ 0 := (map_ne_zero_iff ι ι.toRingHom.injective).2 hb0
    have : ι (res x) = ρ a' / ρ b' := by
      rw [e1, e2, eq_div_iff hιb]
      exact (map_mul ι _ _).symm.trans (congrArg ι hx)
    have hd : ρ a' / ρ b' ∈ IntermediateField.adjoin k (Set.range ρ) :=
      div_mem (IntermediateField.subset_adjoin _ _ ⟨a', rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b', rfl⟩)
    exact (congrArg (fun z => z ∈ IntermediateField.adjoin k (Set.range ρ)) this).mpr hd
  refine ⟨CompletedAlgClosure ν, inferInstance, inferInstance, inferInstance, ρ, hnormρ, hker, ?_, fun c hc => ?_, ?_,
    inferInstance, inferInstance, ?_⟩
  · exact fg_adjoin_range_algHom (hA.1.map K.val) ρ
  · have hcK : ((algebraMap k (Statement.mapToExtension K AK) c : Statement.mapToExtension K AK) : E) ∈ K := by
      rw [Subalgebra.coe_algebraMap]; exact K.algebraMap_mem c
    rw [← ρ.commutes c, hnormρ _ hcK]
    have : (⟨_, hcK⟩ : K) = algebraMap k K c := Subtype.ext (by rw [Subalgebra.coe_algebraMap]; rfl)
    rw [this]; exact seminorm_algebraMap_eq_one w c hc
  · refine ⟨ι (res ⟨f, hfR⟩), hmem _, fun h => ?_, ?_⟩
    · have := hnorm (res ⟨f, hfR⟩)
      rw [h, norm_zero, hν, expNegWithTop_negLog (w.nonneg _)] at this
      exact hf0.ne this
    · rw [hnorm, hν, expNegWithTop_negLog (w.nonneg _)]
      exact hf1.ne
  · refine (denseRange_algClosureInValuationCompletion ν).mono ?_
    rintro _ ⟨e, rfl⟩
    obtain ⟨p, hp0, hp⟩ := exists_polynomial_of_algClosureInValuationCompletion ν e
    rw [SetLike.mem_coe, mem_relAlgClosure_iff_isAlgebraic]
    let φ : WithValuationNorm ν →+* IntermediateField.adjoin k (Set.range ρ) :=
      ((toCompletedAlgClosure ν).codRestrict _ hmem : κ →+* _)
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp

end Foliation.AllRanks.Global.EtaleSpreading
