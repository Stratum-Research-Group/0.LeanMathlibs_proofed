import Desingularization.LogResolution.ContractionFlows.PowNormalForm
open Polynomial IntermediateField

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {k M M' S : Type u} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M']
  [CommRing S] [Algebra k S] {p : ℕ} [Fact p.Prime] [CharP M' p]

lemma pow_ne_of_not_mem_fieldRange {ι : M →ₐ[k] M'} {z : M'} {f : M} (hz : z ^ p = ι f) (hzE : z ∉ ι.fieldRange) :
    ∀ b : ι.fieldRange, b ^ p ≠ ⟨ι f, ⟨f, rfl⟩⟩ := by
  intro b hb
  have h1 : (b : M') ^ p = z ^ p := by rw [hz]; exact congrArg Subtype.val hb
  have h2 : (b : M') = z := by
    have := frobenius_inj M' p
    exact this h1
  exact hzE (h2 ▸ b.2)

lemma isIntegral_fieldRange_of_pow_eq {ι : M →ₐ[k] M'} {z : M'} {f : M} (hz : z ^ p = ι f) :
    IsIntegral ι.fieldRange z := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨X ^ p - C ⟨ι f, ⟨f, rfl⟩⟩, monic_X_pow_sub_C _ hp0.ne', ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, hz]; simp

lemma minpoly_eq_X_pow_sub_C_of_pow_eq {ι : M →ₐ[k] M'} {z : M'} {f : M} (hz : z ^ p = ι f) (hzE : z ∉ ι.fieldRange) :
    minpoly ι.fieldRange z = X ^ p - C ⟨ι f, ⟨f, rfl⟩⟩ := by
  have hp : p.Prime := Fact.out
  refine (minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp (pow_ne_of_not_mem_fieldRange hz hzE))
    ?_ (monic_X_pow_sub_C _ hp.pos.ne')).symm
  rw [aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C, hz]; simp

lemma exists_aeval_eq_of_pow_eq {ι : M →ₐ[k] M'} {z : M'} {f : M} (hz : z ^ p = ι f)
    (htop : ι.fieldRange ⊔ IntermediateField.adjoin k {z} = ⊤) (x : M') :
    ∃ q : (ι.fieldRange)[X], aeval z q = x := by
  have hx : x ∈ (ι.fieldRange)⟮z⟯ := by
    have : x ∈ ((ι.fieldRange)⟮z⟯).restrictScalars k := by
      rw [restrictScalars_adjoin_eq_sup, htop]; exact mem_top
    exact this
  have : x ∈ ((ι.fieldRange)⟮z⟯).toSubalgebra := hx
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (isIntegral_fieldRange_of_pow_eq hz).isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at this
  obtain ⟨q, hq⟩ := this; exact ⟨q, hq⟩

lemma ringHom_ext_of_pow_eq {ι : M →ₐ[k] M'} {z : M'} {f : M} (hz : z ^ p = ι f)
    (htop : ι.fieldRange ⊔ IntermediateField.adjoin k {z} = ⊤) {T : Type u} [CommRing T]
    (h1 h2 : M' →+* T) (hι : ∀ h, h1 (ι h) = h2 (ι h)) (hzz : h1 z = h2 z) : h1 = h2 := by
  ext x
  obtain ⟨q, rfl⟩ := exists_aeval_eq_of_pow_eq hz htop x
  rw [aeval_def, hom_eval₂, hom_eval₂, hzz]
  congr 1
  ext b
  obtain ⟨h, hh⟩ := b.2
  simp only [RingHom.comp_apply]
  show h1 (b : M') = h2 (b : M')
  rw [← hh]; exact hι h

noncomputable def invOnFieldRange (ι : M →ₐ[k] M') (b : ι.fieldRange) : M :=
  Classical.choose ((AlgHom.mem_fieldRange).1 b.2)

lemma apply_invOnFieldRange (ι : M →ₐ[k] M') (b : ι.fieldRange) : ι (invOnFieldRange ι b) = b :=
  Classical.choose_spec ((AlgHom.mem_fieldRange).1 b.2)

lemma invOnFieldRange_eq_of_apply_eq (ι : M →ₐ[k] M') {b : ι.fieldRange} {h : M} (hb : ι h = b) : invOnFieldRange ι b = h :=
  ι.toRingHom.injective (by show ι _ = ι h; rw [apply_invOnFieldRange, hb])

noncomputable def fieldRangeInvRingHom (ι : M →ₐ[k] M') : ι.fieldRange →+* M where
  toFun := invOnFieldRange ι
  map_one' := invOnFieldRange_eq_of_apply_eq ι (by simp)
  map_mul' a b := invOnFieldRange_eq_of_apply_eq ι (by simp [apply_invOnFieldRange])
  map_zero' := invOnFieldRange_eq_of_apply_eq ι (by simp)
  map_add' a b := invOnFieldRange_eq_of_apply_eq ι (by simp [apply_invOnFieldRange])

theorem exists_algHom_extend_of_pow_eq (ι : M →ₐ[k] M') {z : M'} {f : M} (hz : z ^ p = ι f) (hzE : z ∉ ι.fieldRange)
    (htop : ι.fieldRange ⊔ IntermediateField.adjoin k {z} = ⊤) (φ0 : M →ₐ[k] S) (G : S)
    (hG : G ^ p = φ0 f) : ∃ Ψ' : M' →ₐ[k] S, (∀ h, Ψ' (ι h) = φ0 h) ∧ Ψ' z = G := by
  set E := ι.fieldRange with hE
  let ψE : E →+* S := (φ0 : M →+* S).comp (fieldRangeInvRingHom ι)
  letI : Algebra E S := ψE.toAlgebra
  have hint := isIntegral_fieldRange_of_pow_eq hz
  let pb := adjoin.powerBasis hint
  have hroot : aeval G (minpoly E pb.gen) = 0 := by
    have : pb.gen = AdjoinSimple.gen E z := rfl
    rw [this, minpoly_gen, minpoly_eq_X_pow_sub_C_of_pow_eq hz hzE, map_sub, map_pow, aeval_X, aeval_C]
    show G ^ p - φ0 (invOnFieldRange ι ⟨ι f, _⟩) = 0
    rw [invOnFieldRange_eq_of_apply_eq ι rfl, hG, sub_self]
  let L := pb.lift G hroot
  have hmem : ∀ x : M', x ∈ E⟮z⟯ := by
    intro x
    have : x ∈ (E⟮z⟯).restrictScalars k := by
      rw [restrictScalars_adjoin_eq_sup, htop]; exact mem_top
    exact this
  let incl : M' →+* E⟮z⟯ :=
    { toFun := fun x => ⟨x, hmem x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hι : ∀ h, L.toRingHom (incl (ι h)) = φ0 h := by
    intro h
    have : incl (ι h) = algebraMap E E⟮z⟯ ⟨ι h, ⟨h, rfl⟩⟩ := rfl
    rw [this]
    show L (algebraMap E E⟮z⟯ _) = _
    rw [L.commutes]
    show φ0 (invOnFieldRange ι ⟨ι h, _⟩) = φ0 h
    rw [invOnFieldRange_eq_of_apply_eq ι rfl]
  refine ⟨{ toRingHom := L.toRingHom.comp incl, commutes' := fun c => ?_ }, fun h => hι h, ?_⟩
  · show L.toRingHom (incl (algebraMap k M' c)) = algebraMap k S c
    rw [← ι.commutes c, hι, φ0.commutes]
  · show L (incl z) = G
    have : incl z = pb.gen := rfl
    rw [this, PowerBasis.lift_gen]

end

end Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution
