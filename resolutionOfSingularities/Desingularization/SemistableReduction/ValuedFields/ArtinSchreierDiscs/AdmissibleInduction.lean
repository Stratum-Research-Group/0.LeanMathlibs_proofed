import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.EquivMapInvariance
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics IntermediateField

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.RootAdjunction

section
variable {k : Type u} [Field k] {M M' P : Type u} [Field M] [Field M'] [Algebra k M] [Algebra k M']
  [NormedField P] [IsUltrametricDist P] [Algebra k P] (p : ℕ) (ι : M →ₐ[k] M') {m : ℕ}
  (B : IntermediateField k M) (η : M' →ₐ[k] P) (Ψ : M →ₐ[k] series m P)

def natInclusion (N : IntermediateField k M') (hN : ι.fieldRange ≤ N) : M →ₐ[k] N where
  toFun x := ⟨ι x, hN ⟨x, rfl⟩⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' x y := Subtype.ext (map_mul ι x y)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' x y := Subtype.ext (map_add ι x y)
  commutes' c := Subtype.ext (ι.commutes c)

def IsAdmissibleAt (N : IntermediateField k M') : Prop :=
  ∃ (hN : ι.fieldRange ≤ N) (yN : Fin m → N) (ΨN : N →ₐ[k] series m P) (c : Fin m → series m P),
    IsRelativelySeparating (B.map (natInclusion ι N hN)) yN ∧ IsFibration (B.map (natInclusion ι N hN)) yN (η.comp N.val) ΨN ∧ IsRadical p c ∧
    (∀ h, ΨN (natInclusion ι N hN h) = subst c (Ψ h)) ∧ spanClosure c ΨN

theorem isAdmissibleAt_fieldRange {y : Fin m → M} (hy : IsRelativelySeparating B y) (hf : IsFibration B y (η.comp ι) Ψ) :
    IsAdmissibleAt p ι B η Ψ ι.fieldRange := by
  let e : M ≃ₐ[k] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have he : (e : M →ₐ[k] ι.fieldRange) = natInclusion ι ι.fieldRange le_rfl := AlgHom.ext fun x => rfl
  have hη : (η.comp ι.fieldRange.val).comp (e : M →ₐ[k] ι.fieldRange) = η.comp ι :=
    AlgHom.ext fun x => rfl
  refine ⟨le_rfl, fun i => e (y i), Ψ.comp (e.symm : ι.fieldRange →ₐ[k] M), fun i => X i, ?_, ?_,
    isRadical_X p, fun h => ?_, spanClosed_X _⟩
  · rw [← he]; exact isRelSeparable_map e hy
  · rw [← he]; exact isFiber_map e (by rw [hη]; exact hf)
  · rw [← he, subst_self]; simp

theorem isGood_succ [hp : Fact p.Prime] [CharP M' p] (hR : ExistsFibrationExtensionAdjoinPthRoot k p) (hBig : LargeAction k P)
    {y' : Fin m → M'} (hy' : IsRelativelySeparating (B.map ι) y') {a : ℕ} (hpow : ∀ g : M', g ^ p ^ a ∈ ι.fieldRange)
    (N : IntermediateField k M') (hN : IsAdmissibleAt p ι B η Ψ N) (htop : N ≠ ⊤) :
    ∃ N', N < N' ∧ IsAdmissibleAt p ι B η Ψ N' := by
  classical
  obtain ⟨hNr, yN, ΨN, c, hrel, hfib, hrad, hcomp, hspan⟩ := hN
  obtain ⟨w, hw⟩ : ∃ w : M', w ∉ N := by
    by_contra h; push Not at h; exact htop (eq_top_iff.2 fun x _ => h x)
  have hex : ∃ i, w ^ p ^ i ∈ N := ⟨a, hNr (hpow w)⟩
  have hi : w ^ p ^ Nat.find hex ∈ N := Nat.find_spec hex
  have hi0 : Nat.find hex ≠ 0 := by
    intro h0; apply hw; have := hi; rw [h0] at this; simpa using this
  set z := w ^ p ^ (Nat.find hex - 1) with hzdef
  have hz : z ∉ N := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hi0) one_pos)
  have hzp : z ^ p ∈ N := by
    have : z ^ p = w ^ p ^ Nat.find hex := by
      rw [hzdef, ← _root_.pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
    rw [this]; exact hi
  set N' := N ⊔ IntermediateField.adjoin k {z}
  have hle : N ≤ N' := le_sup_left
  have hzN' : z ∈ N' := (le_sup_right : IntermediateField.adjoin k {z} ≤ N') (mem_adjoin_simple_self k z)
  have hlt : N < N' := lt_of_le_of_ne hle (fun h => hz (h ▸ hzN'))
  let incl := IntermediateField.inclusion hle
  have hNr' : ι.fieldRange ≤ N' := hNr.trans hle
  have hBB : (B.map (natInclusion ι N hNr)).map incl = B.map (natInclusion ι N' hNr') := by rw [IntermediateField.map_map]; rfl
  have hBMapComp : (B.map (natInclusion ι N hNr)).map N.val = B.map ι := by rw [IntermediateField.map_map]; rfl
  have hη : (η.comp N'.val).comp incl = η.comp N.val := AlgHom.ext fun _ => rfl
  have htop' : incl.fieldRange ⊔ IntermediateField.adjoin k {(⟨z, hzN'⟩ : N')} = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    set S := incl.fieldRange ⊔ IntermediateField.adjoin k {(⟨z, hzN'⟩ : N')}
    have hS : N' ≤ S.map N'.val := by
      apply sup_le
      · intro x hx
        exact ⟨⟨x, hle hx⟩, (le_sup_left : incl.fieldRange ≤ S) (AlgHom.mem_fieldRange.2 ⟨⟨x, hx⟩, rfl⟩),
          rfl⟩
      · rw [adjoin_simple_le_iff]
        exact ⟨⟨z, hzN'⟩, (le_sup_right : IntermediateField.adjoin k {(⟨z, hzN'⟩ : N')} ≤ S)
          (mem_adjoin_simple_self k _), rfl⟩
    obtain ⟨x', hx', hxx⟩ := hS hx
    have : x' = ⟨x, hx⟩ := Subtype.ext hxx
    rw [← this]; exact hx'
  obtain ⟨D, hD, hDf⟩ := derivation_condition N.val (B.map (natInclusion ι N hNr)) (by rw [hBMapComp]; exact hy')
    (z := z) (f := ⟨z ^ p, hzp⟩) rfl (by rw [fieldRange_val]; exact hz)
  obtain ⟨y'', Ψ'', c'', hrel'', hfib'', hrad'', hcomp'', hspan''⟩ :=
    hR N N' P incl m (B.map (natInclusion ι N hNr)) yN (η.comp N'.val) ΨN ⟨z, hzN'⟩ ⟨z ^ p, hzp⟩ hBig hrel
      (by rw [hη]; exact hfib) (Subtype.ext rfl) htop' ⟨D, hD, hDf⟩
  rw [hBB] at hrel'' hfib''
  refine ⟨N', hlt, hNr', y'', Ψ'', fun i => subst c'' (c i), hrel'', hfib'', isRadical_comp hrad hrad'',
    fun h => ?_, ?_⟩
  · have : natInclusion ι N' hNr' h = incl (natInclusion ι N hNr h) := rfl
    rw [this, hcomp'', hcomp, IsAdmissible.subst_subst hrad.1.1 hrad''.1.1]
  · exact spanClosed_comp hrad.1.1 hrad''.1.1 incl hcomp'' hspan hspan''
end

section
variable {k : Type u} [Field k] {M M' P : Type u} [Field M] [Field M'] [Algebra k M] [Algebra k M']
  [NormedField P] [IsUltrametricDist P] [Algebra k P] (p : ℕ) [hp : Fact p.Prime] [CharP M' p]
  (ι : M →ₐ[k] M') {m : ℕ} (B : IntermediateField k M) (η : M' →ₐ[k] P) (Ψ : M →ₐ[k] series m P)

theorem finiteDimensional_over [Algebra.EssFiniteType k M'] {a : ℕ} (hpow : ∀ g : M', g ^ p ^ a ∈ ι.fieldRange)
    (N : IntermediateField k M') (hN : ι.fieldRange ≤ N) : FiniteDimensional N M' := by
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k M'
  have hint : ∀ x ∈ (s : Set M'), _root_.IsIntegral N x := fun x _ =>
    ⟨Polynomial.X ^ (p ^ a) - Polynomial.C ⟨x ^ p ^ a, hN (hpow x)⟩,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hp.out.ne_zero), by simp⟩
  haveI := finiteDimensional_adjoin hint
  have htop : adjoin N (s : Set M') = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ adjoin k (s : Set M') := by rw [hs]; trivial
    have : adjoin k (s : Set M') ≤ (adjoin N (s : Set M')).restrictScalars k :=
      adjoin_le_iff.2 (subset_adjoin N _)
    exact this hx
  rw [htop] at this
  exact (IntermediateField.topEquiv (F := N) (E := M')).toLinearEquiv.finiteDimensional

theorem isGood_top [Algebra.EssFiniteType k M'] (hR : ExistsFibrationExtensionAdjoinPthRoot k p) (hBig : LargeAction k P)
    {y' : Fin m → M'} (hy' : IsRelativelySeparating (B.map ι) y') {a : ℕ} (hpow : ∀ g : M', g ^ p ^ a ∈ ι.fieldRange)
    {y : Fin m → M} (hy : IsRelativelySeparating B y) (hf : IsFibration B y (η.comp ι) Ψ) : IsAdmissibleAt p ι B η Ψ ⊤ := by
  suffices H : ∀ n, ∀ N, IsAdmissibleAt p ι B η Ψ N → Module.finrank N M' = n → IsAdmissibleAt p ι B η Ψ ⊤ from
    H _ _ (isAdmissibleAt_fieldRange p ι B η Ψ hy hf) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N hN hn
  by_cases htop : N = ⊤
  · rw [← htop]; exact hN
  obtain ⟨N', hlt, hN'⟩ := isGood_succ p ι B η Ψ hR hBig hy' hpow N hN htop
  haveI := finiteDimensional_over p ι hpow N hN.1
  exact ih _ (hn ▸ finrank_lt_of_gt hlt) N' hN' rfl
end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.RootAdjunction
