import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.RelativeHenselization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.ThickLocalUniformization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [CompleteSpace Ω] [IsAlgClosed Ω]

def normLtOneIdeal (A : Subalgebra k Ω) : Ideal A := Ideal.span {f : A | ‖(f : Ω)‖ < 1}

omit [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] in
theorem isPresentedFunctionWithResidue_groundSubalgebra_iff {κ : Subfield Ω} (hκ : IsFFiniteSubfield κ) {A : Subalgebra k Ω} (h : κ.toSubring ≤ A.toSubring) {F : (A →+* Ω) → Ω} {a : A} :
    IsPresentedFunctionWithResidue (groundSubalgebra κ A) (normLtOneIdeal A) F a ↔ (letI := algebraOfLE h; HenselianFunctions.IsPresentedFunctionWithResidue κ (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal A.toSubring) F a) := by
  letI := algebraOfLE h
  exact IsPresentedFunction.groundIn_iff_overField (R := A.toSubring) hκ h fun _ => rfl

theorem exists_finset_of_mem_localHenselizationOver (κ : Subfield Ω) (B : Subalgebra k Ω) (hB : ∀ f ∈ B, ‖f‖ ≤ 1) (z : Ω) (hz : z ∈ localHenselizationOver κ (normValuation Ω) B) :
    ∃ (U : Finset Ω) (z₀ : Ω), z₀ ∈ U ∧ (↑U : Set Ω) ⊆ centerLocalization (normValuation Ω) B ∧ ‖z - z₀‖ < 1 ∧
      ∀ (A : Subalgebra k Ω) (_ : (↑U : Set Ω) ⊆ A) (hz : z₀ ∈ A), (∀ c ∈ κ, c ∈ A) → IsFFiniteSubfield κ →
        ∃ F : (A →+* Ω) → Ω, IsPresentedFunctionWithResidue (groundSubalgebra κ A) (normLtOneIdeal A) F ⟨z₀, hz⟩ ∧ F (A.val : A →+* Ω) = z := by
  obtain ⟨U, z₀, h1, h2, h3, h4⟩ := Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization.exists_finset_of_mem_localHenselizationOver κ (normValuation Ω) (fun _ => rfl) B hB z hz
  refine ⟨U, z₀, h1, h2, h3, fun A hU hz₀ hκA hκ => ?_⟩
  obtain ⟨F, hF, hFz⟩ := h4 A.toSubring hκA hU hz₀
  exact ⟨F, (isPresentedFunctionWithResidue_groundSubalgebra_iff hκ hκA).2 hF, hFz⟩

omit [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] in
theorem identityPrinciple_iff_forall_isPresentedFunction {κ : Subfield Ω} (hκ : IsFFiniteSubfield κ) {A : Subalgebra k Ω} (h : κ.toSubring ≤ A.toSubring) :
    IdentityPrinciple κ A.toSubring h ↔ ∀ F : (A →+* Ω) → Ω, IsPresentedFunction (groundSubalgebra κ A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = 0 →
      ∀ χ : A →+* Ω, Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) χ → F χ = 0 :=
  ⟨fun hi F ⟨a, hF⟩ h0 χ hχ => hi F ⟨a, (isPresentedFunctionWithResidue_groundSubalgebra_iff hκ h).1 hF⟩ h0 χ hχ,
    fun hi F ⟨a, hF⟩ h0 χ hχ => hi F ⟨a, (isPresentedFunctionWithResidue_groundSubalgebra_iff hκ h).2 hF⟩ h0 χ hχ⟩

omit [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] in
theorem map_algebraMap_of_isPerfectPrimeField [hk : Desingularization.LogResolution.IsPerfectPrimeField k] {D : Type u} [Semiring D] [Algebra k D] (φ : D →+* Ω) (c : k) :
    φ (algebraMap k D c) = algebraMap k Ω c :=
  (bot_le : (⊥ : Subfield k) ≤ (φ.comp (algebraMap k D)).eqLocusField (algebraMap k Ω)) (hk.prime c)

omit [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] in
theorem mem_henselValues_of_isPresentedFunctionWithResidue {κ : Subfield Ω} (hκ : IsFFiniteSubfield κ) {A : Subalgebra k Ω} (h : κ.toSubring ≤ A.toSubring) {F : (A →+* Ω) → Ω} {a : A}
    (hF : IsPresentedFunctionWithResidue (groundSubalgebra κ A) (normLtOneIdeal A) F a) : F (A.val : A →+* Ω) ∈ henselValues κ A.toSubring :=
  ⟨h, F, a, (isPresentedFunctionWithResidue_groundSubalgebra_iff hκ h).1 hF, rfl⟩

theorem of_isAdmissible_of_forall_isPresentedFunction (κ : Subfield Ω) (A : Subalgebra k Ω) (hA : ∀ f ∈ A, ‖f‖ ≤ 1) (h : κ.toSubring ≤ A.toSubring)
    (hκ : IsFFiniteSubfield κ) (hid : IdentityPrinciple κ A.toSubring h) (g : Ω →+* Ω) (Hs : Set Ω) (ρ : ℝ) (hρ : ρ < 1) (hl : ∀ c ∈ κ, ‖g c - c‖ ≤ ρ)
    (hκH : (κ : Set Ω) ⊆ Hs) (hHs : ∀ h ∈ Hs, ∃ F, IsPresentedFunction (groundSubalgebra κ A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g h)
    (χ : A.toSubring →+* Ω) (hχ : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsAdmissible (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal A.toSubring) χ) : letI := algebraOfLE h
    ∃ Γ : Algebra.adjoin κ Hs →+* Ω, (∀ d : Algebra.adjoin κ Hs, (∃ F, HenselianFunctions.IsHenselFunction κ (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal A.toSubring) F ∧ F A.toSubring.subtype = g d) ∧
        ∀ F, HenselianFunctions.IsHenselFunction κ (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal A.toSubring) F → F A.toSubring.subtype = g d → F χ = Γ d) ∧
      ∃ ρ' : ℝ, ρ' < 1 ∧ ∀ c : κ, ‖Γ (algebraMap κ _ c) - χ ⟨c, h c.2⟩‖ ≤ ρ' := by
  obtain ⟨e, ⟨t⟩⟩ := IsPresentedFunction.exists_taylorDatum_of_isFFiniteField hκ
  haveI : Fact (ringChar κ).Prime := ⟨hκ.2.1⟩
  haveI : CharP κ (ringChar κ) := ringChar.charP κ
  refine LocalHenselization.exists_ringHom_closure_of_henselValues κ t A.toSubring h hA hid g Hs (fun x hx => ?_) ρ hρ (fun c => hl c c.2) (fun b => ?_) χ hχ
  · obtain ⟨F, ⟨a, hF⟩, hFx⟩ := hHs x hx
    rw [← hFx]; exact mem_henselValues_of_isPresentedFunctionWithResidue hκ h hF
  · obtain ⟨F, ⟨a, hF⟩, hFx⟩ := hHs _ (hκH (t.s b).2)
    have h2 := mem_henselValues_of_isPresentedFunctionWithResidue hκ h
      (IsPresentedFunction.add hF (IsPresentedFunction.neg (IsPresentedFunction.const (F := Ω) (g := groundSubalgebra κ A) (I := normLtOneIdeal A) (⟨t.s b, h (t.s b).2⟩ : A))))
    rw [← hFx, sub_eq_add_neg]; exact h2

theorem exists_ringHom_adjoin_of_identityPrinciple (κ : Subfield Ω) (A : Subalgebra k Ω) (hA : ∀ f ∈ A, ‖f‖ ≤ 1) (h : κ.toSubring ≤ A.toSubring)
    (hκ : IsFFiniteSubfield κ) (hid : IdentityPrinciple κ A.toSubring h) (g : Ω →+* Ω) (Hs : Set Ω) (ρ : ℝ) (hρ : ρ < 1) (hl : ∀ c ∈ κ, ‖g c - c‖ ≤ ρ)
    (hκH : (κ : Set Ω) ⊆ Hs) (hHs : ∀ h ∈ Hs, ∃ F, IsPresentedFunction (groundSubalgebra κ A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g h)
    (χ : A →+* Ω) (hχ : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) χ) :
    ∃ Γ : Algebra.adjoin κ Hs →+* Ω, (∀ d : Algebra.adjoin κ Hs, (∃ F, IsPresentedFunction (groundSubalgebra κ A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g d) ∧
        ∀ F, IsPresentedFunction (groundSubalgebra κ A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g d → F χ = Γ d) ∧
      ∃ ρ' : ℝ, ρ' < 1 ∧ ∀ (d : Algebra.adjoin κ Hs) (f : A), (d : Ω) ∈ κ → (d : Ω) = f → ‖Γ d - χ f‖ ≤ ρ' := by
  obtain ⟨Γ, h1, ρ', hρ', h2⟩ := of_isAdmissible_of_forall_isPresentedFunction κ A hA h hκ hid g Hs ρ hρ hl hκH hHs χ hχ
  refine ⟨Γ, fun d => ⟨?_, fun F ⟨a, hF⟩ hFx => (h1 d).2 F ⟨a, (isPresentedFunctionWithResidue_groundSubalgebra_iff hκ h).1 hF⟩ hFx⟩, ρ', hρ', fun d f hd hdf => ?_⟩
  · obtain ⟨F, ⟨a, hF⟩, hFx⟩ := (h1 d).1
    exact ⟨F, ⟨a, (isPresentedFunctionWithResidue_groundSubalgebra_iff hκ h).2 hF⟩, hFx⟩
  · have e1 : f = ⟨(d : Ω), h hd⟩ := Subtype.ext hdf.symm
    have e2 : d = algebraMap κ _ ⟨d, hd⟩ := Subtype.ext rfl
    rw [e1]; nth_rw 1 [e2]; exact h2 ⟨d, hd⟩

omit [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] in
theorem mem_adjoin_subfield_of_mem_adjoin [hk : Desingularization.LogResolution.IsPerfectPrimeField k] (κ : Subfield Ω) (Hs : Set Ω) : ∀ x ∈ Algebra.adjoin k Hs, x ∈ Algebra.adjoin κ Hs := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap c =>
    have : algebraMap k Ω c ∈ κ := (bot_le : (⊥ : Subfield k) ≤ κ.comap (algebraMap k Ω)) (hk.prime c)
    exact (Algebra.adjoin κ Hs).algebraMap_mem ⟨_, this⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

omit [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] in
theorem exists_algHom_adjoin_eq_restrict [Desingularization.LogResolution.IsPerfectPrimeField k] (κ : Subfield Ω) (Hs : Set Ω) (Γ : Algebra.adjoin κ Hs →+* Ω) :
    ∃ Γ' : Algebra.adjoin k Hs →ₐ[k] Ω, ∀ x, Γ' x = Γ ⟨x, mem_adjoin_subfield_of_mem_adjoin κ Hs x x.2⟩ := by
  let φ : Algebra.adjoin k Hs →+* Ω :=
    { toFun := fun x => Γ ⟨x, mem_adjoin_subfield_of_mem_adjoin κ Hs x x.2⟩
      map_one' := Γ.map_one
      map_mul' := fun x y => Γ.map_mul ⟨x, mem_adjoin_subfield_of_mem_adjoin κ Hs x x.2⟩ ⟨y, mem_adjoin_subfield_of_mem_adjoin κ Hs y y.2⟩
      map_zero' := Γ.map_zero
      map_add' := fun x y => Γ.map_add ⟨x, mem_adjoin_subfield_of_mem_adjoin κ Hs x x.2⟩ ⟨y, mem_adjoin_subfield_of_mem_adjoin κ Hs y y.2⟩ }
  exact ⟨⟨φ, map_algebraMap_of_isPerfectPrimeField φ⟩, fun _ => rfl⟩

theorem exists_algHom_adjoin_of_eval_eq_zero [hk : Desingularization.LogResolution.IsPerfectPrimeField k] (κ : Subfield Ω) (A : Subalgebra k Ω) (hA : ∀ f ∈ A, ‖f‖ ≤ 1) (hκA : ∀ c ∈ κ, c ∈ A)
    (hκ : IsFFiniteSubfield κ) (hid : ∀ F : (A →+* Ω) → Ω, IsPresentedFunction (groundSubalgebra κ A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = 0 →
      ∀ χ : A →+* Ω, Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) χ → F χ = 0)
    (g : Ω ≃ₐ[k] Ω) (Hs : Set Ω) (hl : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ κ, ‖g c - c‖ ≤ ρ) (hκH : (κ : Set Ω) ⊆ Hs)
    (hHs : ∀ h ∈ Hs, ∃ F, IsPresentedFunction (groundSubalgebra κ A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g h)
    (χ : A →ₐ[k] Ω) (hχ : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (χ : A →+* Ω)) :
    ∃ Γ : Algebra.adjoin k Hs →ₐ[k] Ω,
      (∃ θu : ℝ, θu < 1 ∧ ∀ (h : Algebra.adjoin k Hs) (f : A), (h : Ω) ∈ κ → (h : Ω) = f → ‖Γ h - χ f‖ ≤ θu) ∧
      ∀ (h : Algebra.adjoin k Hs), (∃ F, IsPresentedFunction (groundSubalgebra κ A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g h) ∧
        ∀ F, IsPresentedFunction (groundSubalgebra κ A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h → F (χ : A →+* Ω) = Γ h := by
  obtain ⟨ρ, hρ, hl⟩ := hl
  have h : κ.toSubring ≤ A.toSubring := fun c hc => hκA c hc
  obtain ⟨g', hg'⟩ : ∃ g' : Ω →+* Ω, ∀ x, g' x = g x := ⟨g, fun _ => rfl⟩
  simp only [← hg'] at hl hHs ⊢
  obtain ⟨Γ, h1, ρ', hρ', h2⟩ := exists_ringHom_adjoin_of_identityPrinciple κ A hA h hκ ((identityPrinciple_iff_forall_isPresentedFunction hκ h).2 hid) g' Hs ρ hρ hl hκH hHs _ hχ
  obtain ⟨Γ', hΓ'⟩ := exists_algHom_adjoin_eq_restrict (k := k) κ Hs Γ
  refine ⟨Γ', ⟨ρ', hρ', fun x f hx hxf => ?_⟩, fun x => ?_⟩
  · rw [hΓ']; exact h2 _ f hx hxf
  · rw [hΓ']; exact h1 ⟨x, mem_adjoin_subfield_of_mem_adjoin κ Hs x x.2⟩

end Desingularization.LogResolution.PushedBall.RelativeHenselization
