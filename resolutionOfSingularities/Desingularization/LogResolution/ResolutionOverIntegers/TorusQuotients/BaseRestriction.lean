import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_comapBase_iff {R' : Subalgebra k K'} {a : K} : a ∈ comapBase R' ↔ algebraMap K K' a ∈ R' := Iff.rfl

theorem isUnitIn_comapBase_iff {R' : Subalgebra k K'} {x : K} : IsUnitIn (comapBase R') x ↔ IsUnitIn R' (algebraMap K K' x) := by
  unfold IsUnitIn
  rw [mem_comapBase_iff, mem_comapBase_iff, map_inv₀]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, (map_ne_zero _).2 h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, (map_ne_zero _).1 h2, h3⟩

def restrict (w' : LocalSeminorm k K') : LocalSeminorm k K where
  R := comapBase w'.R
  v := fun x => w'.v (algebraMap K K' x)
  junk := fun x hx => w'.junk _ hx
  nonneg := fun x => w'.nonneg _
  one := by simp [w'.one]
  mul := fun x hx y hy => by simpa [map_mul] using w'.mul _ hx _ hy
  add := fun x hx y hy => by simpa [map_add] using w'.add _ hx _ hy
  triv := fun c => by
    show w'.v (algebraMap K K' (algebraMap k K c)) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]; exact w'.triv c
  supp := fun x hx => by
    show w'.v (algebraMap K K' x) = 0 ↔ ¬ IsUnitIn (comapBase w'.R) x
    rw [w'.supp (algebraMap K K' x) hx, isUnitIn_comapBase_iff]

theorem restrictsTo_restrict (w' : LocalSeminorm k K') : w'.RestrictsTo (restrict w' : LocalSeminorm k K) := ⟨rfl, fun _ => rfl⟩
end

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem comapBase_comapBase (R'' : Subalgebra k K'') :
    comapBase (K := K) (K' := K') (comapBase (K := K') (K' := K'') R'') = comapBase (K := K) (K' := K'') R'' := by
  ext x
  rw [mem_comapBase_iff, mem_comapBase_iff, mem_comapBase_iff, ← IsScalarTower.algebraMap_apply]

theorem restrictsTo_trans {w'' : LocalSeminorm k K''} {w₁ : LocalSeminorm k K'} {w₀ : LocalSeminorm k K} (h1 : w''.RestrictsTo w₁) (h0 : w₁.RestrictsTo w₀) :
    w''.RestrictsTo w₀ := by
  refine ⟨?_, fun f => ?_⟩
  · rw [h0.1, h1.1, comapBase_comapBase]
  · rw [h0.2, h1.2, ← IsScalarTower.algebraMap_apply]

theorem restrictsTo_cancel_left {w'' : LocalSeminorm k K''} {w₁ : LocalSeminorm k K'} {w₀ : LocalSeminorm k K} (h1 : w''.RestrictsTo w₁) (h0 : w''.RestrictsTo w₀) :
    w₁.RestrictsTo w₀ := by
  refine ⟨?_, fun f => ?_⟩
  · rw [h0.1, h1.1, comapBase_comapBase]
  · rw [h0.2, h1.2, ← IsScalarTower.algebraMap_apply]

theorem transcendental_adjoin_range {l : ℕ} (v : Fin l → K') (μ : K'') (hμ : Transcendental K' μ) :
    Transcendental (Algebra.adjoin K (Set.range fun i => algebraMap K' K'' (v i))) μ := by
  set S := Algebra.adjoin K (Set.range fun i => algebraMap K' K'' (v i))
  have hS : ∀ s : S, (s : K'') ∈ Set.range (algebraMap K' K'') := by
    have hle : S ≤ (IsScalarTower.toAlgHom K K' K'').range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, rfl⟩
    intro s
    obtain ⟨y, hy⟩ := hle s.2
    exact ⟨y, hy⟩
  intro halg
  apply hμ
  obtain ⟨p, hp0, hp⟩ := halg
  have hl : p.map (algebraMap S K'') ∈ Polynomial.lifts (algebraMap K' K'') := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact hS _
  obtain ⟨q, hq⟩ := hl
  simp only [Polynomial.coe_mapRingHom] at hq
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    apply hp0
    have h0 : p.map (algebraMap S K'') = 0 := by rw [← hq, Polynomial.map_zero]
    exact (Polynomial.map_eq_zero_iff (f := algebraMap S K'') (fun a b h => Subtype.ext h)).1 h0
  · rw [← Polynomial.aeval_map_algebraMap K'', hq, Polynomial.aeval_map_algebraMap]
    exact hp

theorem algebraicIndependent_snoc {l : ℕ} (v : Fin l → K') (μ : K'') (hv : AlgebraicIndependent K v)
    (hμ : Transcendental K' μ) :
    AlgebraicIndependent K (Fin.snoc (fun i => algebraMap K' K'' (v i)) μ : Fin (l + 1) → K'') := by
  have h1 : AlgebraicIndependent K (fun i => algebraMap K' K'' (v i)) :=
    hv.map' (f := IsScalarTower.toAlgHom K K' K'') (algebraMap K' K'').injective
  have h3 := (AlgebraicIndependent.option_iff (x := fun i => algebraMap K' K'' (v i)) (a := μ)).2
    ⟨h1, transcendental_adjoin_range v μ hμ⟩
  refine (algebraicIndependent_equiv' finSuccEquivLast ?_).2 h3
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

theorem adjoin_range_snoc_eq_top {l : ℕ} (v : Fin l → K') (μ : K'')
    (hv : IntermediateField.adjoin K (Set.range v) = ⊤) (hμ : IntermediateField.adjoin K' {μ} = ⊤) :
    IntermediateField.adjoin K (Set.range (Fin.snoc (fun i => algebraMap K' K'' (v i)) μ : Fin (l + 1) → K''))
      = ⊤ := by
  set E := IntermediateField.adjoin K (Set.range (Fin.snoc (fun i => algebraMap K' K'' (v i)) μ : Fin (l + 1) → K''))
  have hK' : ∀ y : K', algebraMap K' K'' y ∈ E := by
    intro y
    have hy : y ∈ IntermediateField.adjoin K (Set.range v) := by rw [hv]; trivial
    have hmap : (IsScalarTower.toAlgHom K K' K'') y ∈
        (IntermediateField.adjoin K (Set.range v)).map (IsScalarTower.toAlgHom K K' K'') := ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map] at hmap
    refine IntermediateField.adjoin.mono _ _ _ ?_ hmap
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨Fin.castSucc i, by simp⟩
  have hμE : μ ∈ E := IntermediateField.subset_adjoin _ _ ⟨Fin.last l, by simp⟩
  let E' : IntermediateField K' K'' := E.toSubfield.toIntermediateField (fun y => hK' y)
  have hle : IntermediateField.adjoin K' {μ} ≤ E' := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hμE
  rw [hμ] at hle
  rw [eq_top_iff]
  intro x _
  exact hle (IntermediateField.mem_top (x := x))
end

theorem snoc_single_zero {l : ℕ} (i : Fin l) :
    (Fin.snoc (Pi.single i (1 : ℤ)) 0 : Fin (l + 1) → ℤ) = Pi.single (Fin.castSucc i) 1 := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [(Fin.castSucc_lt_last i).ne']
  · simp [Pi.single_apply, Fin.castSucc_inj]

theorem snoc_zero_one {l : ℕ} :
    (Fin.snoc (0 : Fin l → ℤ) 1 : Fin (l + 1) → ℤ) = Pi.single (Fin.last l) 1 := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · simp [(Fin.castSucc_lt_last j).ne]

theorem snoc_zero_zero {l : ℕ} : (Fin.snoc (0 : Fin l → ℤ) 0 : Fin (l + 1) → ℤ) = 0 := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
