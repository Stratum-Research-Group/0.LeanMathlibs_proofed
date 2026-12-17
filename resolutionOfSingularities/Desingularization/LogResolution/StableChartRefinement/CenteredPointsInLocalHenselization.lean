import Desingularization.LogResolution.StableChartRefinement.ImageOnBaseExtension
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {M : ℕ}

theorem mem_centerSubalgebraAdjoin_of_mem_sup (C : ValuationChart (normValuation Ω) K) (b : Fin M → Ω) {z : Ω} (hz : z ∈ C.R ⊔ Algebra.adjoin k (range b)) :
    z ∈ centerSubalgebraSupAdjoin C b := ⟨z, hz, 1, Subalgebra.one_mem _, by simp, by simp⟩

theorem mem_centerSubalgebraAdjoin_of_mem_centerRing (C : ValuationChart (normValuation Ω) K) (b : Fin M → Ω) {z : Ω} (hz : z ∈ C.R) : z ∈ centerSubalgebraSupAdjoin C b :=
  mem_centerSubalgebraAdjoin_of_mem_sup C b ((le_sup_left : C.R ≤ _) hz)

theorem apply_mem_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) K) (b : Fin M → Ω) (i : Fin M) : b i ∈ centerSubalgebraSupAdjoin C b :=
  mem_centerSubalgebraAdjoin_of_mem_sup C b ((le_sup_right : Algebra.adjoin k (range b) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem exists_isCentredPoint_localHenselization_extending (hP1 : ExistsProductChart k Ω) (hLH : PointsExtendToHenselization k Ω) (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) {b b' : Fin M → Ω}
    (hgb : IsGaussTuple (normValuation Ω) K.val b 1) (hgb' : IsGaussTuple (normValuation Ω) (imageOnBase Y) b' 1) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ b)) :
    ∃ Pt : S →ₐ[k] Ω, IsCentredPoint S ![] Pt ∧ (∀ (f : K) (f' : S), (f : Ω) ∈ X.C₂.R → (f' : Ω) = f → Pt f' = imageOnBase Y f) ∧
      ∀ i (f' : S), (f' : Ω) = b i → Pt f' = b' i := by
  obtain ⟨C', hC'R, -, hG', -⟩ := hP1 K X.C₂ M b hgb
  have hRS : ∀ z ∈ centerSubalgebraSupAdjoin X.C₂ b, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hz
  have hS' : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun z hz => hRS z (by rw [← hC'R]; exact hz)
  obtain ⟨hex, -, -⟩ := hLH κg (adjoinTuple K b) C' (hG' _ X.secondChart_isCenterOfFiniteType) (X.isFull_adjoinTuple (fun _ => zero_lt_one) hgb) S hle hS'
  obtain ⟨Qb, hQK, hQb_b, hQb⟩ := exists_algHom_extending_imageOnBase Y hgb hgb'
  have hC'Ra : C'.R ≤ centerSubalgebraSupAdjoin X.C₂ b := hC'R.le
  let π₀ : C'.R →ₐ[k] Ω := (Qb.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X b))).comp (Subalgebra.inclusion hC'Ra)
  have hpt0 : IsCentredPoint C'.R ![] π₀ :=
    ⟨fun f => (isCentredPoint_extension_of_isGaussTuple Y hY hgb hgb' Qb hQb).1 (Subalgebra.inclusion hC'Ra f), fun i => Fin.elim0 i⟩
  obtain ⟨π, ⟨hπpt, hπc⟩, -⟩ := hex π₀ hpt0
  have hval : ∀ (f' : S) (hf : (f' : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ b), π f' = Qb ⟨f', centerSubalgebraAdjoin_le_adjoinTuple X b hf⟩ := by
    intro f' hf
    have hf' : (f' : Ω) ∈ C'.R := by rw [hC'R]; exact hf
    have h2 : π (Subalgebra.inclusion hle ⟨f', hf'⟩) = π₀ ⟨f', hf'⟩ := by rw [← AlgHom.comp_apply, hπc]
    rw [show Subalgebra.inclusion hle ⟨f', hf'⟩ = f' from Subtype.ext rfl] at h2
    rw [h2]; rfl
  refine ⟨π, hπpt, fun f f' hf e => ?_, fun i f' hf' => ?_⟩
  · have hz : (f' : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ b := by rw [e]; exact mem_centerSubalgebraAdjoin_of_mem_centerRing X.C₂ b hf
    rw [hval f' hz, ← hQK]
    congr 1; exact Subtype.ext e
  · have hz : (f' : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ b := by rw [hf']; exact apply_mem_centerSubalgebraAdjoin X.C₂ b i
    rw [hval f' hz, ← hQb_b i]
    congr 1; exact Subtype.ext hf'

theorem algHom_eq_of_isCentredPoint_of_agree (hP1 : ExistsProductChart k Ω) (hLH : PointsExtendToHenselization k Ω) (C : ValuationChart (normValuation Ω) K) (hG : C.IsCenterOfFiniteType κg) (hF : IsFull (normValuation Ω) K) {b : Fin M → Ω}
    (hgb : IsGaussTuple (normValuation Ω) K.val b 1) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C b))
    (π₁ π₂ : S →ₐ[k] Ω) (h₁ : IsCentredPoint S ![] π₁) (h₂ : IsCentredPoint S ![] π₂)
    (hR : ∀ f : S, (f : Ω) ∈ C.R → π₁ f = π₂ f) (hb : ∀ i (f : S), (f : Ω) = b i → π₁ f = π₂ f) :
    π₁ = π₂ := by
  obtain ⟨C', hC'R, -, hG', -⟩ := hP1 K C M b hgb
  have hRS : ∀ z ∈ centerSubalgebraSupAdjoin C b, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact LocalHenselization.mem_localHenselization (mem_centerSubalgebraAdjoin_of_mem_ground hG b) hz
  have hS' : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun z hz => hRS z (by rw [← hC'R]; exact hz)
  obtain ⟨hex, -, -⟩ := hLH κg (adjoinTuple K b) C' (hG' _ hG)
    ((isFull_iff_isFull_adjoinTuple ⟨_, hG.choose_spec.1⟩ (fun _ => zero_lt_one) hgb).1 hF) S hle hS'
  let E : Subalgebra k Ω :=
    { carrier := {z | ∃ h : z ∈ S, π₁ ⟨z, h⟩ = π₂ ⟨z, h⟩}
      mul_mem' := by
        rintro x y ⟨h1, e⟩ ⟨h1', e'⟩
        refine ⟨S.mul_mem h1 h1', ?_⟩
        show π₁ (⟨x, h1⟩ * ⟨y, h1'⟩) = π₂ (⟨x, h1⟩ * ⟨y, h1'⟩)
        rw [map_mul, map_mul, e, e']
      add_mem' := by
        rintro x y ⟨h1, e⟩ ⟨h1', e'⟩
        refine ⟨S.add_mem h1 h1', ?_⟩
        show π₁ (⟨x, h1⟩ + ⟨y, h1'⟩) = π₂ (⟨x, h1⟩ + ⟨y, h1'⟩)
        rw [map_add, map_add, e, e']
      algebraMap_mem' := fun c => by
        refine ⟨S.algebraMap_mem c, ?_⟩
        show π₁ (algebraMap k S c) = π₂ (algebraMap k S c)
        rw [AlgHom.commutes, AlgHom.commutes] }
  have hB : C.R ⊔ Algebra.adjoin k (range b) ≤ E := by
    refine sup_le (fun z hz => ⟨hRS z (mem_centerSubalgebraAdjoin_of_mem_centerRing C b hz), hR _ hz⟩) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨hRS _ (apply_mem_centerSubalgebraAdjoin C b i), hb i _ rfl⟩
  have hRa : ∀ z (hz : z ∈ centerSubalgebraSupAdjoin C b), π₁ ⟨z, hRS z hz⟩ = π₂ ⟨z, hRS z hz⟩ := by
    intro z hz
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hz
    obtain ⟨hgS, eg⟩ := hB hg
    obtain ⟨hhS, eh⟩ := hB hh
    have hh0 : h ≠ 0 := by rintro rfl; simp at h1
    have hinv : h⁻¹ ∈ S := hRS _ ⟨1, Subalgebra.one_mem _, h, hh, h1, by rw [one_div]⟩
    have hu : (⟨h, hhS⟩ : S) * ⟨h⁻¹, hinv⟩ = 1 := Subtype.ext (by simp [hh0])
    have hne : π₁ ⟨h, hhS⟩ ≠ 0 := by
      intro h0; have := congrArg π₁ hu; rw [map_mul, h0, zero_mul, map_one] at this; exact zero_ne_one this
    have e1 : (⟨g / h, hRS _ ⟨g, hg, h, hh, h1, rfl⟩⟩ : S) * ⟨h, hhS⟩ = ⟨g, hgS⟩ :=
      Subtype.ext (by simp [div_mul_cancel₀ _ hh0])
    have a1 := congrArg π₁ e1
    have a2 := congrArg π₂ e1
    rw [map_mul] at a1 a2
    have : π₁ ⟨g / h, hRS _ ⟨g, hg, h, hh, h1, rfl⟩⟩ * π₁ ⟨h, hhS⟩ =
        π₂ ⟨g / h, hRS _ ⟨g, hg, h, hh, h1, rfl⟩⟩ * π₁ ⟨h, hhS⟩ := by
      rw [a1, eg, ← a2, eh]
    exact mul_right_cancel₀ hne this
  let π₀ : C'.R →ₐ[k] Ω := π₁.comp (Subalgebra.inclusion hle)
  have hpt0 : IsCentredPoint C'.R ![] π₀ := ⟨fun f => h₁.1 (Subalgebra.inclusion hle f), fun i => Fin.elim0 i⟩
  obtain ⟨π, -, huniq⟩ := hex π₀ hpt0
  have e1 := huniq π₁ ⟨h₁, rfl⟩
  have e2 := huniq π₂ ⟨h₂, by
    ext f
    have hf : (f : Ω) ∈ centerSubalgebraSupAdjoin C b := by rw [← hC'R]; exact f.2
    exact (hRa f hf).symm⟩
  rw [e1, e2]

omit [Desingularization.LogResolution.IsPerfectPrimeField k] in
theorem map_mem_localHenselization_of_isUniformlyNearId [CompleteSpace Ω] {B B' : Subalgebra k Ω} (H : LocalHenselization.HenselizationSubalgebra κg (normValuation Ω) B') (g : Ω ≃ₐ[k] Ω)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (hl : IsUniformlyNearId κg g)
    (hB : ∀ f ∈ B, g f ∈ H.S) {f : Ω} (hf : f ∈ localHenselization κg (normValuation Ω) B) : g f ∈ localHenselization κg (normValuation Ω) B' :=
  H.map_mem_localHenselization g (fun z => NNReal.eq (hg z)) hl hB hf

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
