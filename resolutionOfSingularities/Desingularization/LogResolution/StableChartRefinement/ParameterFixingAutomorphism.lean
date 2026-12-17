import Desingularization.LogResolution.StableChartRefinement.CenteredPointImage
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem mem_of_mem_firstChart_centerRing (X : ChartTower p K a FF ℓA) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a))
    {f : Ω} (hf : f ∈ X.C₁.R) : f ∈ S := by
  rw [← SetLike.mem_coe, hS]
  exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X ⟨f, (le_sup_left : X.C₂.R ≤ _) ((X.h₂ true).le.1.1 hf), 1, Subalgebra.one_mem _,
    by simp, by simp⟩

theorem exists_fixesParameterAndMatchesPoints (hBig : IsLargeHahnField k Ω) (hLH : PointsExtendToHenselization k Ω) (hP1 : ExistsProductChart k Ω)
    (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hKfin : IsSmall K) (hIso : AutomorphismPreservesGaussNorm Y) (hPt : ExistsUniquePoint Y)
    (hSex : ∃ S : Subalgebra k Ω, (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) ∧ ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S)
    (hCU : ∀ Qa : adjoinTuple K a →ₐ[k] Ω, (∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) →
      (∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i) →
      IsGaussTuple (normValuation Ω) Qa.fieldRange.val (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru]))
    (hSymm : ∀ (t : Fin n) (S : Subalgebra k Ω), (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) →
      (∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) → ∀ (π : S →ₐ[k] Ω), IsPointOfImage Y S π → ∀ (g₁ : Ω ≃ₐ[k] Ω), (∀ z, ‖g₁ z‖ = ‖z‖) →
      (∀ i, g₁ (a i) = a i) → (∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g f₀ → g₁ (π f₀) = π f') →
      ∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g.symm f₀ → g₁ (π f') = π f₀)
    (hInd' : ∀ (t : Fin n) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)),
      (∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) → ∀ (π : S →ₐ[k] Ω), IsPointOfImage Y S π → ∀ (Qa : adjoinTuple K a →ₐ[k] Ω),
      (∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) → (∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i) →
      (∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q) →
      ∀ (σ₁ : adjoinTuple K a →ₐ[k] Ω), (∀ z : firstChartRingAdjoin X, σ₁ ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z z.2⟩ = pointCompAutomorphism X t S hS π z) →
      ∀ (g₁ : Ω ≃ₐ[k] Ω), (∀ x, g₁ (Qa x) = σ₁ x) →
      ∀ (Qa' : adjoinTuple (adjoinTuple K ![Y.u]) a →ₐ[k] Ω),
        (∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) a), (f : Ω) = f' → Qa' f' = Y.Q f) →
        (∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) a), (f' : Ω) = a i → Qa' f' = a i) →
        ∀ (f : adjoinTuple K ![Y.u]) (h : adjoinTuple (adjoinTuple K ![Y.u]) a), (f : Ω) ∈ K → (FF t).g f = h → g₁ (Y.Q f) = Qa' h) :
    ∀ t, ∃ Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c), FixesParameterAndMatchesPoints Y t Φ₁ := by
  intro t
  obtain ⟨S, hS, hSinv⟩ := hSex
  obtain ⟨⟨π, hπ⟩, huniq⟩ := hPt S hS
  obtain ⟨Qa, hQK, hQa_a, hQa⟩ := exists_algHom_adjoinTuple_extending_imageOnBase Y hg1 hga
  obtain ⟨σ₁, g₁, hσR, hg₁n, hg₁Q, hg₁c, hg₁u⟩ :=
    exists_isometric_algEquiv_extending_point hBig hLH hP1 Y hY hg1 hga hKfin hIso t S hS π hπ Qa hQK hQa_a hQa (hCU Qa hQK hQa_a)
  have hRS : ∀ w ∈ centerSubalgebraSupAdjoin X.C₂ a, w ∈ S := fun w hw => by
    rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hw
  have hR1Ra : ∀ f ∈ X.C₁.R, f ∈ centerSubalgebraSupAdjoin X.C₂ a := fun f hf =>
    ⟨f, (le_sup_left : X.C₂.R ≤ _) ((X.h₂ true).le.1.1 hf), 1, Subalgebra.one_mem _, by simp, by simp⟩
  have hπR1 : ∀ (f₀ : S) (hf : (f₀ : Ω) ∈ X.C₁.R), π f₀ = Qa ⟨f₀, mem_adjoinTuple_of_mem_firstChartRingAdjoin X _ ((le_sup_left : X.C₁.R ≤ firstChartRingAdjoin X) hf)⟩ :=
    fun f₀ hf => apply_eq_of_isPointOfImage Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ f₀ (hR1Ra _ hf)
  have hg₁R : ∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g f₀ → g₁ (π f₀) = π f' := by
    intro f₀ f' hf hf'
    rw [hπR1 f₀ hf, hg₁Q, hσR ⟨f₀, (le_sup_left : X.C₁.R ≤ firstChartRingAdjoin X) hf⟩, pointCompAutomorphism_apply]
    congr 1; exact Subtype.ext hf'.symm
  have hg₁a : ∀ i, g₁ (a i) = a i := by
    intro i
    have ha : a i ∈ firstChartRingAdjoin X := (le_sup_right : Algebra.adjoin k (range a) ≤ firstChartRingAdjoin X) (Algebra.subset_adjoin ⟨i, rfl⟩)
    have e1 : Qa ⟨a i, mem_adjoinTuple_of_mem_firstChartRingAdjoin X _ ha⟩ = a i := hQa_a i
    have := hg₁Q ⟨a i, mem_adjoinTuple_of_mem_firstChartRingAdjoin X _ ha⟩
    rw [e1, hσR ⟨a i, ha⟩, pointCompAutomorphism_apply] at this
    rw [this]
    have hai : (FF t).g (a i) = a i := (FF t).apply_param_eq i
    exact hπ.2.2 i _ (by simp [hai])
  have hsym := hSymm t S hS hSinv π hπ g₁ hg₁n hg₁a hg₁R
  let L' := adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)
  have haL : ∀ i, a i ∈ L' := fun i => (le_sup_right : adjoin k _ ≤ L') (subset_adjoin k _ ⟨Fin.castAdd _ i, by simp⟩)
  have hcL : ∀ i, Y.c i ∈ L' := fun i => (le_sup_right : adjoin k _ ≤ L') (subset_adjoin k _ ⟨Fin.natAdd _ i, by simp⟩)
  have huQ : Y.u ∈ Y.Q.fieldRange :=
    ⟨⟨Y.u, (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩, Y.Q_u _ rfl⟩
  have huL : Y.u ∈ L' := (le_sup_left : Y.Q.fieldRange ≤ L') huQ
  have hKQ : ∀ (x : Ω) (hx : x ∈ K), Y.Q ⟨x, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hx⟩ =
      Qa (IntermediateField.inclusion le_sup_left ⟨x, hx⟩) := fun x hx => by rw [hQK]; rfl
  have hF0L : Qa.fieldRange ≤ L' := by
    rintro _ ⟨x, rfl⟩
    refine forall_map_mem_of_mem_sup_adjoin (L₀ := K) (s := range a) Qa L' (fun x hx => ?_) (fun x hx => ?_) x
    · rw [show (⟨x, _⟩ : adjoinTuple K a) = IntermediateField.inclusion le_sup_left ⟨x, hx⟩ from rfl, hQK]
      exact (le_sup_left : Y.Q.fieldRange ≤ L') ⟨_, rfl⟩
    · obtain ⟨i, rfl⟩ := hx
      rw [show (⟨a i, _⟩ : adjoinTuple K a) = ⟨a i, apply_mem_adjoinTuple i⟩ from rfl, hQa_a]; exact haL i
  let Eh := RelativeHenselization.sharpClosureIntermediateField Y.pushedGround L'
  have hL'h : ∀ y ∈ L', y ∈ Eh := fun y hy => RelativeHenselization.le_sharpClosureIntermediateField hy
  have hκQa : ∀ c ∈ Y.pushedGround, c ∈ Qa.fieldRange := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨_, (hKQ c (X.mem_of_mem_ground _ hc)).symm⟩
  have hπE : ∀ z : S, π z ∈ Eh := fun z =>
    RelativeHenselization.henselizationOver_mono hκQa hF0L (mem_henselizationOver_of_isPointOfImage hLH hP1 Y hY hg1 hga S hS π hπ Qa hQK hQa_a hQa z)
  have hσh : ∀ x, σ₁ x ∈ Eh := by
    intro x
    obtain ⟨y, hy, z, hz, -, hx⟩ := exists_eq_div_of_mem_firstChartRingAdjoin X x x.2
    have ex : x = (⟨y, mem_adjoinTuple_of_mem_firstChartRingAdjoin X y hy⟩ : adjoinTuple K a) / ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z hz⟩ := Subtype.ext (by rw [hx]; rfl)
    rw [ex, map_div₀, hσR ⟨y, hy⟩, hσR ⟨z, hz⟩, pointCompAutomorphism_apply, pointCompAutomorphism_apply]
    exact Eh.div_mem (hπE _) (hπE _)
  have hu0 : ∀ (x : Ω) (hx : x ∈ range ![Y.u]), x = Y.u := by
    rintro x ⟨i, rfl⟩; rw [Subsingleton.elim i 0]; rfl
  have hmemQ : ∀ y ∈ Y.Q.fieldRange, g₁ y ∈ Eh := by
    rintro _ ⟨x, rfl⟩
    refine forall_map_mem_of_mem_sup_adjoin (L₀ := K) (s := range ![Y.u]) ((g₁ : Ω →ₐ[k] Ω).comp Y.Q) Eh
      (fun x hx => ?_) (fun x hx => ?_) x
    · show g₁ (Y.Q _) ∈ Eh
      rw [hKQ x hx, hg₁Q]; exact hσh _
    · show g₁ (Y.Q _) ∈ Eh
      have hx' := hu0 x hx
      subst hx'
      rw [Y.Q_u _ rfl, hg₁u]; exact hL'h _ huL
  have hsymQ : ∀ (x : Ω) (hx : x ∈ X.C₁.R),
      g₁.symm (Y.Q ⟨x, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (mem_of_mem_centerRing X.C₁ hx)⟩) ∈ Eh := by
    intro x hx
    let f₀ : S := ⟨x, mem_of_mem_firstChart_centerRing X S hS hx⟩
    let f' : S := ⟨(FF t).g.symm x, by rw [← SetLike.mem_coe, hS]; exact (X.g_mem t x hx).2⟩
    have hQf : Y.Q ⟨x, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (mem_of_mem_centerRing X.C₁ hx)⟩ = π f₀ :=
      (hπ.2.1 _ f₀ ((X.h₂ true).le.1.1 hx) rfl).symm
    rw [hQf, ← hsym f₀ f' hx rfl, AlgEquiv.symm_apply_apply]
    exact hπE f'
  have hmemQ' : ∀ y ∈ Y.Q.fieldRange, g₁.symm y ∈ Eh := by
    rintro _ ⟨x, rfl⟩
    refine forall_map_mem_of_mem_sup_adjoin (L₀ := K) (s := range ![Y.u]) ((g₁.symm : Ω →ₐ[k] Ω).comp Y.Q) Eh
      (fun x hx => ?_) (fun x hx => ?_) x
    · show g₁.symm (Y.Q _) ∈ Eh
      obtain ⟨_, B, hB, hR⟩ := X.C₁.aff
      obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 x).1 hx
      have hBR : ∀ y ∈ B, y ∈ X.C₁.R := fun y hy => by
        rw [← SetLike.mem_coe, hR]; exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩
      have e : (⟨g / h, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hx⟩ : adjoinTuple K ![Y.u]) =
          ⟨g, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (mem_of_mem_centerRing X.C₁ (hBR g hg))⟩ /
          ⟨h, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (mem_of_mem_centerRing X.C₁ (hBR h hh))⟩ := Subtype.ext (by simp)
      rw [e, map_div₀, map_div₀]
      exact Eh.div_mem (hsymQ g (hBR g hg)) (hsymQ h (hBR h hh))
    · show g₁.symm (Y.Q _) ∈ Eh
      have hx' := hu0 x hx
      subst hx'
      rw [Y.Q_u _ rfl, ← hg₁u, AlgEquiv.symm_apply_apply]; exact hL'h _ huL
  have hfix : ∀ i, g₁ (Fin.append a Y.c i) = Fin.append a Y.c i := fun i =>
    Fin.addCases (fun j => by simp [hg₁a]) (fun j => by simp [hg₁c]) i
  have hfixs : ∀ i, g₁.symm (Fin.append a Y.c i) = Fin.append a Y.c i := fun i => by
    conv_lhs => rw [← hfix i]
    exact AlgEquiv.symm_apply_apply _ _
  have hmemL : ∀ i, Fin.append a Y.c i ∈ L' := fun i =>
    (le_sup_right : adjoin k _ ≤ L') (subset_adjoin k _ ⟨i, rfl⟩)
  have h1 : ∀ y ∈ L', g₁ y ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation Ω) L' :=
    RelativeHenselization.apply_mem_henselizationOver_of_generators g₁ _ hmemQ (by rintro _ ⟨i, rfl⟩; rw [hfix]; exact RelativeHenselization.mem_henselizationOver_of_mem (hmemL i))
  have h2 : ∀ y ∈ L', g₁.symm y ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation Ω) L' :=
    RelativeHenselization.apply_mem_henselizationOver_of_generators g₁.symm _ hmemQ' (by rintro _ ⟨i, rfl⟩; rw [hfixs]; exact RelativeHenselization.mem_henselizationOver_of_mem (hmemL i))
  have hlk : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ Y.pushedGround, ‖g₁ c - c‖ ≤ ρ := by
    obtain ⟨θ, hθ, hb⟩ := exists_norm_le_lt_one_of_isCentredPoint hLH hP1 X.C₂ X.secondChart_isCenterOfFiniteType X.full hga S hS π ⟨hπ.1.1, fun i => Fin.elim0 i⟩
    obtain ⟨ρ, hρ, hl⟩ := (FF t).linked
    refine ⟨θ, hθ, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hc1 : (c : Ω) ∈ X.C₁.R := mem_centerRing_of_isCenterOfFiniteType X.G₁ _ hc
    let f₀ : S := ⟨c, mem_of_mem_firstChart_centerRing X S hS hc1⟩
    let f' : S := ⟨(FF t).g c, by rw [← SetLike.mem_coe, hS]; exact (X.g_mem t _ hc1).1⟩
    have hQf : Y.Q c = π f₀ := (hπ.2.1 c f₀ ((X.h₂ true).le.1.1 hc1) rfl).symm
    show ‖g₁ (Y.Q c) - Y.Q c‖ ≤ θ
    rw [hQf, hg₁R f₀ f' hc1 rfl, ← map_sub]
    exact hb _ ((hl _ hc).trans_lt hρ)
  have hV : IsSmallFiniteTypeOverGround Y.pushedGround L' := hY.2.2.2.2.1.1.adjoinTuple norm_algebraMap_eq_one_of_ne_zero _
  let Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c) :=
    { g := g₁, iso := hg₁n, apply_param_eq := hfix, linked := hlk,
      hens_eq := RelativeHenselization.image_henselizationOver_eq hV.isFFiniteSubfield hV.mem_of_mem_ground (RelativeHenselization.norm_eq_one_of_isAffineModel_of_ne_zero hV.1.choose_spec) g₁ hg₁n hlk h1 h2 }
  refine ⟨Φ₁, hg₁u, ?_, hInd' t S hS hSinv π hπ Qa hQK hQa_a hQa σ₁ hσR g₁ hg₁Q⟩
  intro S' hS' π' hpt' hQ' ha' f hf f'
  have hSS : S' = S := SetLike.coe_injective (hS'.trans hS.symm)
  subst hSS
  have hππ : π' = π := huniq π' π ⟨hpt', hQ', ha'⟩ hπ
  subst hππ
  let f₀ : S' := ⟨f, mem_of_mem_firstChart_centerRing X S' hS hf⟩
  have hQf : Y.Q f = π' f₀ := (hπ.2.1 f f₀ ((X.h₂ true).le.1.1 hf) rfl).symm
  refine ⟨fun hf' => ?_, fun hf' => ?_⟩
  · show g₁ (Y.Q f) = π' f'
    rw [hQf]; exact hg₁R f₀ f' hf hf'
  · show g₁.symm (Y.Q f) = π' f'
    rw [hQf, ← hsym f₀ f' hf hf', AlgEquiv.symm_apply_apply]

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
