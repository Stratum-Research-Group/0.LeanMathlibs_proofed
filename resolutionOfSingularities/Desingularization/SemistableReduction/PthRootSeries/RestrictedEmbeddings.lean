import Desingularization.SemistableReduction.PthRootSeries.SeparabilityCriteria
open Polynomial IntermediateField

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution

section
variable {A A' M M' : Type u} [Field A] [Field A'] [Field M] [Field M'] [Algebra A M] [Algebra A' M']
  {K1 : IntermediateField A M} {F2 : IntermediateField A' M'} (ι : M →+* M')

def restrictHom (h : ∀ c ∈ K1, ι c ∈ F2) : K1 →+* F2 where
  toFun c := ⟨ι c, h c c.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

variable {ι}

lemma aeval_map_restrictHom (h : ∀ c ∈ K1, ι c ∈ F2) (q : K1[X]) (x : M) :
    aeval (ι x) (q.map (restrictHom ι h)) = ι (aeval x q) := by
  rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]; rfl

lemma isAlgebraic_map_of_isAlgebraic (h : ∀ c ∈ K1, ι c ∈ F2) {x : M} (hx : IsAlgebraic K1 x) : IsAlgebraic F2 (ι x) := by
  obtain ⟨q, hq0, hq⟩ := hx
  refine ⟨q.map (restrictHom ι h), (Polynomial.map_ne_zero_iff (restrictHom ι h).injective).2 hq0, ?_⟩
  rw [aeval_map_restrictHom, hq, map_zero]

lemma isSeparable_map_of_isSeparable (h : ∀ c ∈ K1, ι c ∈ F2) {x : M} (hx : IsSeparable K1 x) : IsSeparable F2 (ι x) := by
  have h0 : aeval (ι x) ((minpoly K1 x).map (restrictHom ι h)) = 0 := by rw [aeval_map_restrictHom, minpoly.aeval, map_zero]
  exact (Polynomial.Separable.map (f := restrictHom ι h) hx).of_dvd (minpoly.dvd F2 (ι x) h0)

end

section
variable {k M M' P : Type u} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M'] [Field P]

lemma adjoin_le_subfield {B : IntermediateField k M} {S : Set M} {T : Subfield M}
    (hB : ∀ b ∈ B, b ∈ T) (hS : S ⊆ T) : ∀ c ∈ IntermediateField.adjoin B S, c ∈ T := by
  intro c hc
  have : (IntermediateField.adjoin B S).toSubfield ≤ T := by
    rw [adjoin_toSubfield]
    refine (Subfield.closure_le).2 (Set.union_subset ?_ hS)
    rintro _ ⟨b, rfl⟩; exact hB b b.2
  exact this hc

variable {p : ℕ} [Fact p.Prime] [CharP M' p]

theorem isSeparable_adjoin_update_pthRoot (ι : M →ₐ[k] M') {B : IntermediateField k M} {m : ℕ} {y : Fin m → M}
    (hsep : UniversalPolydiscs.IsSeparatingTranscendenceBasisOver B y) (φ' : M' →+* P) {δ : Fin m → M → P}
    (hδ : ∀ l, IsDerivationOn (φ'.comp (ι : M →+* M')) ⊤ (δ l)) (hδB : ∀ l, ∀ b ∈ B, δ l b = 0)
    (hA : (derivMatrix y δ).det ≠ 0) {f : M} {a : Fin m} (hla : gradientCoords y δ f a ≠ 0)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin B (Set.range (Function.update y a f))) M)
    {z : M'} (hz : z ^ p = ι f) (htop : ι.fieldRange ⊔ IntermediateField.adjoin k {z} = ⊤) :
    ∀ g : M', IsSeparable
      (IntermediateField.adjoin (B.map ι) (Set.range (Function.update (fun b => ι (y b)) a z))) g := by
  classical
  set y' := Function.update (fun b => ι (y b)) a z with hy'
  set F'' := IntermediateField.adjoin (B.map ι) (Set.range y') with hF''
  have hy'a : y' a = z := Function.update_self _ _ _
  have hy'b : ∀ b, b ≠ a → y' b = ι (y b) := fun b hb => Function.update_of_ne hb _ _
  have hzF : z ∈ F'' := subset_adjoin _ _ ⟨a, hy'a⟩
  have hBImageMem : ∀ b ∈ B, ι b ∈ F'' := fun b hb =>
    F''.algebraMap_mem ⟨ι b, (IntermediateField.mem_map B).2 ⟨b, hb, rfl⟩⟩
  have hyF : ∀ b, b ≠ a → ι (y b) ∈ F'' := by
    intro b hb; rw [← hy'b b hb]; exact subset_adjoin _ _ ⟨b, rfl⟩
  set x := ι (y a) with hx
  have hK1 : ∀ c ∈ IntermediateField.adjoin B (Set.range (Function.update y a f)), (ι : M →+* M') c ∈ F'' := by
    refine adjoin_le_subfield (T := F''.toSubfield.comap (ι : M →+* M')) (fun b hb => hBImageMem b hb) ?_
    rintro _ ⟨c, rfl⟩
    by_cases hc : c = a
    · subst hc; rw [Function.update_self]
      show ι f ∈ F''; rw [← hz]; exact pow_mem hzF p
    · rw [Function.update_of_ne hc]; exact hyF c hc
  have hxalg : IsAlgebraic F'' x := isAlgebraic_map_of_isAlgebraic hK1 (halg.isAlgebraic (y a))
  have hxsep : IsSeparable F'' x := by
    refine isSeparable_of_derivation_eq_zero F'' hxalg fun N hN hxN D hD hDF => ?_
    let e : M → P := fun h => φ' (D (ι h))
    have he : IsDerivationOn (φ'.comp (ι : M →+* M')) (N.comap (ι : M →+* M')) e := by
      constructor
      · intro a ha b hb
        show φ' (D (ι (a + b))) = φ' (D (ι a)) + φ' (D (ι b))
        rw [map_add, hD.add (ι a) ha (ι b) hb, map_add]
      · intro a ha b hb
        show φ' (D (ι (a * b))) = φ' (ι a) * φ' (D (ι b)) + φ' (ι b) * φ' (D (ι a))
        rw [map_mul, hD.mul (ι a) ha (ι b) hb, map_add, map_mul, map_mul]; rfl
    have hyN : ∀ s, y s ∈ N.comap (ι : M →+* M') := by
      intro s; by_cases hs : s = a
      · subst hs; exact hxN
      · exact hN _ (hyF s hs)
    have hfN : f ∈ N.comap (ι : M →+* M') := by
      show ι f ∈ N; rw [← hz]; exact pow_mem (hN z hzF) p
    have hch := derivationOn_eq_sum_gradientCoords_mul hsep hδ hδB hA (N := N.comap (ι : M →+* M')) (fun b hb => hN _ (hBImageMem b hb)) hyN he
      (fun b hb => by simp only [e]; rw [hDF _ (hBImageMem b hb), map_zero]) hfN
    have hef : e f = 0 := by
      simp only [e]
      rw [← hz, hD.map_pow (hN z hzF) p, CharP.cast_eq_zero, zero_mul, zero_mul, map_zero]
    rw [hef, Finset.sum_eq_single a] at hch
    · have := (mul_eq_zero.1 hch.symm).resolve_left hla
      exact (map_eq_zero_iff φ' φ'.injective).1 this
    · intro b _ hb; simp only [e]; rw [hDF _ (hyF b hb), map_zero, mul_zero]
    · simp
  set E := F''⟮x⟯ with hE
  have hKE : ∀ c ∈ IntermediateField.adjoin B (Set.range y), (ι : M →+* M') c ∈ E := by
    refine adjoin_le_subfield (T := E.toSubfield.comap (ι : M →+* M'))
      (fun b hb => E.algebraMap_mem ⟨ι b, hBImageMem b hb⟩) ?_
    rintro _ ⟨s, rfl⟩
    by_cases hs : s = a
    · subst hs; exact mem_adjoin_simple_self F'' x
    · exact E.algebraMap_mem ⟨ι (y s), hyF s hs⟩
  have hEsep : Algebra.IsSeparable F'' E := (isSeparable_adjoin_simple_iff_isSeparable F'' M').2 hxsep
  have hι : ∀ h, IsSeparable F'' (ι h) := fun h =>
    IsSeparable.of_algebra_isSeparable_of_isSeparable F'' (isSeparable_map_of_isSeparable hKE (hsep.2 h))
  have hzs : IsSeparable F'' z := isSeparable_algebraMap (F := F'') (K := M') ⟨z, hzF⟩
  let T : IntermediateField k M' := (separableClosure F'' M').toSubfield.toIntermediateField
    (fun c => by
      show IsSeparable F'' (algebraMap k M' c)
      rw [← ι.commutes c]; exact hι _)
  have hle : ι.fieldRange ⊔ IntermediateField.adjoin k {z} ≤ T := by
    refine sup_le ?_ ((adjoin_simple_le_iff).2 hzs)
    rintro _ ⟨h, rfl⟩; exact hι h
  intro g
  have hg : g ∈ T := hle (htop ▸ IntermediateField.mem_top)
  exact hg

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution
