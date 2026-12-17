import Desingularization.LogResolution.PushedValuations.TorusActionHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace TorusFamily
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable abbrev baseFieldImage (Y : PushedValuationWithFamilies X) : IntermediateField k Ω :=
  (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))).fieldRange

theorem gaussVariable_mem_adjoinTuple (Y : PushedValuationWithFamilies X) : Y.u ∈ adjoinTuple K ![Y.u] := by
  have := ChartCast.apply_mem_adjoinTuple K ![Y.u] 0; simpa using this

theorem embedding_mem_of_gaussVariable_mem (Y : PushedValuationWithFamilies X) (E : IntermediateField k Ω) (hK : ∀ f : adjoinTuple K ![Y.u], (f : Ω) ∈ K → Y.Q f ∈ E)
    (hu : Y.u ∈ E) (f : adjoinTuple K ![Y.u]) : Y.Q f ∈ E := by
  let L := adjoinTuple K ![Y.u]
  let S : Subfield L := E.toSubfield.comap (Y.Q : L →+* Ω)
  let T : Subfield Ω := S.map (L.val : L →+* Ω)
  let T' : IntermediateField k Ω :=
    { carrier := T, mul_mem' := fun ha hb => T.mul_mem ha hb, one_mem' := T.one_mem,
      add_mem' := fun ha hb => T.add_mem ha hb, zero_mem' := T.zero_mem,
      algebraMap_mem' := fun x => ⟨algebraMap k L x, by
        show Y.Q (algebraMap k L x) ∈ E
        rw [AlgHom.commutes]; exact E.algebraMap_mem x, rfl⟩,
      inv_mem' := fun _ hx => T.inv_mem hx }
  have hBaseLeImage : K ≤ T' := fun z hz => ⟨⟨z, (le_sup_left : K ≤ L) hz⟩, hK _ hz, rfl⟩
  have huT : adjoin k (Set.range ![Y.u]) ≤ T' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    refine ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Y⟩, ?_, rfl⟩
    show Y.Q ⟨Y.u, gaussVariable_mem_adjoinTuple Y⟩ ∈ E
    rw [Y.Q_u _ rfl]; exact hu
  obtain ⟨g, hg, hgf⟩ := (sup_le hBaseLeImage huT : L ≤ T') f.2
  have : g = f := Subtype.ext hgf
  rw [← this]; exact hg

theorem adjoinTuple_baseFieldImage_gaussVariable_eq_fieldRange (Y : PushedValuationWithFamilies X) : adjoinTuple (baseFieldImage Y) ![Y.u] = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ((adjoin_le_iff).2 ?_)
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Y⟩, Y.Q_u _ rfl⟩
  · intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    refine embedding_mem_of_gaussVariable_mem Y _ (fun f hf => ?_) (ChartCast.apply_mem_adjoinTuple _ ![Y.u] 0) f
    refine (le_sup_left : baseFieldImage Y ≤ _) (AlgHom.mem_fieldRange.2 ⟨⟨f, hf⟩, ?_⟩)
    rfl

theorem baseFieldImage_le_fieldRange (Y : PushedValuationWithFamilies X) : baseFieldImage Y ≤ Y.Q.fieldRange := by
  rw [← adjoinTuple_baseFieldImage_gaussVariable_eq_fieldRange]; exact le_sup_left

theorem gaussVariable_mem_fieldRange (Y : PushedValuationWithFamilies X) : Y.u ∈ Y.Q.fieldRange := by
  rw [← adjoinTuple_baseFieldImage_gaussVariable_eq_fieldRange]; have := ChartCast.apply_mem_adjoinTuple (baseFieldImage Y) ![Y.u] 0; simpa using this

theorem adjoinTuple_adjoinTuple_eq_adjoinTuple_baseFieldImage_append (Y : PushedValuationWithFamilies X) {K₀' : IntermediateField k Ω} {m s : ℕ} {T₁ : Fin m → Ω} {b : Fin nA → Ω}
    {u'' : Fin s → Ω} (hT : adjoinTuple K₀' T₁ = adjoinTuple Y.Q.fieldRange b) :
    adjoinTuple (adjoinTuple K₀' T₁) u'' = adjoinTuple (baseFieldImage Y) (Fin.append ![Y.u] (Fin.append b u'')) := by
  rw [hT, ← adjoinTuple_baseFieldImage_gaussVariable_eq_fieldRange, ChartCast.adjoinTuple_adjoinTuple, ChartCast.adjoinTuple_adjoinTuple]

end TorusFamily
end Desingularization.LogResolution.PushedBall.PushedRefinement
