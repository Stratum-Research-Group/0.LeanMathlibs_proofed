import Foliation.AllRanks.Local.Slicing.EnlargementGGTransfer
import Foliation.Algebra.EssentiallyEtaleNormal

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Polynomial Algebra

section Trans

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E] {V : ValuationSubring E}

theorem locV_mono_base {S₁ S₂ : Subalgebra k E} (h : S₁ ≤ S₂) (η : E) : Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S₁ η ≤ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S₂ η := by
  rintro _ ⟨P, Q, hQ, rfl⟩
  let f : S₁ →+* S₂ := (Subalgebra.inclusion h).toRingHom
  have e : ∀ R : Polynomial S₁, aeval η (R.map f) = aeval η R := by
    intro R; simp only [aeval_def, eval₂_map]; rfl
  exact ⟨P.map f, Q.map f, by rw [e]; exact hQ, by rw [e, e]⟩

theorem exists_polynomial_lift_of_coeff_mem {S₁ S₂ : Subalgebra k E} (h : S₁ ≤ S₂) (p : Polynomial S₂) (hc : ∀ n, ((p.coeff n : S₂) : E) ∈ S₁) :
    ∃ q : Polynomial S₁, q.map (Subalgebra.inclusion h).toRingHom = p ∧ (p.Monic → q.Monic) := by
  have hl : p ∈ lifts (Subalgebra.inclusion h).toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hc n⟩, Subtype.ext rfl⟩
  by_cases hm : p.Monic
  · obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hm
    exact ⟨q, hq, fun _ => hqm⟩
  · obtain ⟨q, hq⟩ := hl
    exact ⟨q, hq, fun h' => absurd h' hm⟩

theorem aeval_map_subalgebraInclusion {S₁ S₂ : Subalgebra k E} (h : S₁ ≤ S₂) (q : Polynomial S₁) (z : E) :
    aeval z (q.map (Subalgebra.inclusion h).toRingHom) = aeval z q := by
  simp only [aeval_def, eval₂_map]; rfl

def indEtalePieceAsSubalgebra {B Q : Subalgebra k E} (hBQ : B ≤ Q) (P : @Subalgebra B Q _ _ (Subalgebra.inclusion hBQ).toRingHom.toAlgebra) :
    Subalgebra k E where
  carrier := {z | ∃ h : z ∈ Q, (⟨z, h⟩ : Q) ∈ P}
  mul_mem' := by
    letI := (Subalgebra.inclusion hBQ).toRingHom.toAlgebra
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨Q.mul_mem ha hb, P.mul_mem ha' hb'⟩
  add_mem' := by
    letI := (Subalgebra.inclusion hBQ).toRingHom.toAlgebra
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨Q.add_mem ha hb, P.add_mem ha' hb'⟩
  algebraMap_mem' c := by
    letI := (Subalgebra.inclusion hBQ).toRingHom.toAlgebra
    refine ⟨Q.algebraMap_mem c, ?_⟩
    have : (⟨algebraMap k E c, Q.algebraMap_mem c⟩ : Q) = algebraMap B Q (algebraMap k B c) := Subtype.ext rfl
    rw [this]
    exact P.algebraMap_mem _

set_option maxHeartbeats 1000000 in

theorem isLocalIndEtaleOver_trans_of_valuation (hac : IsAlgClosed E) (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    {B Q T : Subalgebra k E} (hBQ : IsLocalIndEtaleOver B Q) [IsIntegrallyClosed B] [IsNoetherianRing B]
    (hQn : IsIntegrallyClosed Q) (hQT : Q ≤ T) (hQV : ∀ z ∈ Q, z ∈ V)
    (hQdom : ∀ z ∈ Q, V.valuation z = 1 → z⁻¹ ∈ Q)
    (hTV : ∀ z ∈ T, z ∈ V) (hTdom : ∀ z ∈ T, V.valuation z = 1 → z⁻¹ ∈ T)
    (hcov : ∀ z ∈ T, ∃ η ∈ T, Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V Q η ∧ z ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V Q η) : IsLocalIndEtaleOver B T := by
  classical
  obtain ⟨hBQle, hie⟩ := hBQ
  letI aBQ : Algebra B Q := (Subalgebra.inclusion hBQle).toRingHom.toAlgebra
  obtain ⟨hlocBQ, ι, Qα, hdir, hcovQ, hα⟩ := hie
  let Qk : ι → Subalgebra k E := fun i => indEtalePieceAsSubalgebra hBQle (Qα i)
  have hQkQ : ∀ i, Qk i ≤ Q := fun i z hz => hz.1
  have hBQk : ∀ i, B ≤ Qk i := fun i b hb => ⟨hBQle hb, by
    have : (⟨b, hBQle hb⟩ : Q) = algebraMap B Q ⟨b, hb⟩ := Subtype.ext rfl
    rw [this]; exact (Qα i).algebraMap_mem _⟩
  have hmono : ∀ i j, Qα i ≤ Qα j → Qk i ≤ Qk j := fun i j h z hz => ⟨hz.1, h hz.2⟩

  have hess : ∀ i, letI := (Subalgebra.inclusion (hBQk i)).toRingHom.toAlgebra; EssentiallyEtale B (Qk i) := by
    intro i
    letI := (Subalgebra.inclusion (hBQk i)).toRingHom.toAlgebra
    let e : Qα i ≃ₐ[B] Qk i :=
      { toFun := fun q => ⟨((q : Q) : E), (q : Q).2, by simpa using q.2⟩
        invFun := fun z => ⟨⟨z, z.2.1⟩, z.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    exact Curves.Local.Uniformization.essentiallyEtale_of_algEquiv (hα i).2 e
  have hnorm : ∀ i, IsIntegrallyClosed (Qk i) := by
    intro i
    letI := (Subalgebra.inclusion (hBQk i)).toRingHom.toAlgebra
    exact essentiallyEtaleOverNormalIsNormal B (Qk i) (hess i)

  have hfin : ∀ s : Finset E, (∀ z ∈ s, z ∈ Q) → ∃ i, ∀ z ∈ s, z ∈ Qk i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨i, -⟩ := hcovQ 1
      exact ⟨i, by simp⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨i, hi⟩ := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
      obtain ⟨j, hj⟩ := hcovQ ⟨a, hs a (Finset.mem_insert_self a s)⟩
      obtain ⟨l, hil, hjl⟩ := hdir i j
      refine ⟨l, fun z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨_, hjl hj⟩
      · exact hmono i l hil (hi z hz)

  let cf : Polynomial Q → Finset E := fun P => (P.support.image fun n => ((P.coeff n : Q) : E))
  have hcf : ∀ (P : Polynomial Q) (S : Subalgebra k E), (∀ z ∈ cf P, z ∈ S) → ∀ n, ((P.coeff n : Q) : E) ∈ S := by
    intro P S h n
    by_cases hn : n ∈ P.support
    · exact h _ (Finset.mem_image_of_mem _ hn)
    · rw [Polynomial.notMem_support_iff.1 hn]; exact S.zero_mem
  have hcfQ : ∀ P : Polynomial Q, ∀ z ∈ cf P, z ∈ Q := by
    intro P z hz
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hz
    exact (P.coeff n).2

  have hlocV : ∀ (i : ι) (η : E) (P P' : Polynomial Q), V.valuation (aeval η P') = 1 →
      (∀ z ∈ cf P, z ∈ Qk i) → (∀ z ∈ cf P', z ∈ Qk i) → aeval η P / aeval η P' ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V (Qk i) η := by
    intro i η P P' hv hP hP'
    obtain ⟨p, hp, -⟩ := exists_polynomial_lift_of_coeff_mem (hQkQ i) P (hcf _ _ hP)
    obtain ⟨p', hp', -⟩ := exists_polynomial_lift_of_coeff_mem (hQkQ i) P' (hcf _ _ hP')
    refine ⟨p, p', ?_, ?_⟩
    · rw [← aeval_map_subalgebraInclusion (hQkQ i), hp']; exact hv
    · rw [← aeval_map_subalgebraInclusion (hQkQ i) p, hp, ← aeval_map_subalgebraInclusion (hQkQ i) p', hp']
  have hHRs : ∀ i η, Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V Q η → (∀ z ∈ cf (minpoly Q η), z ∈ Qk i) → Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V (Qk i) η := by
    intro i η hη hc
    obtain ⟨q, hq, hqm⟩ := exists_polynomial_lift_of_coeff_mem (hQkQ i) (minpoly Q η) (hcf _ _ hc)
    haveI := hnorm i
    refine Foliation.Curves.LocalToGlobal.isIntegralWithUnitMinpolyDerivative_of_monic (fun s hs => hQV s (hQkQ i hs)) (hqm (minpoly.monic hη.1)) ?_ ?_
    · rw [← aeval_map_subalgebraInclusion (hQkQ i), hq]; exact minpoly.aeval Q η
    · rw [← aeval_map_subalgebraInclusion (hQkQ i), ← derivative_map, hq]; exact hη.2
  let Pc : ι → E → Subalgebra k E := fun i η => Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V (Qk i) η
  have hPcT : ∀ i η, η ∈ T → Pc i η ≤ T := by
    rintro i η hηT _ ⟨P, P', hP', rfl⟩
    have hA := Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset T (fun s hs => hQT (hQkQ i hs)) hηT
    rw [div_eq_mul_inv]
    exact T.mul_mem (hA P) (hTdom _ (hA P') hP')
  have hQkPc : ∀ i η, Qk i ≤ Pc i η := fun i η z hz => Foliation.Curves.LocalToGlobal.subset_unitDenominatorSubalgebra _ η hz
  have hBPc : ∀ i η, B ≤ Pc i η := fun i η => (hBQk i).trans (hQkPc i η)
  have hessP : ∀ i η, Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V (Qk i) η →
      letI := (Subalgebra.inclusion (hBPc i η)).toRingHom.toAlgebra; EssentiallyEtale B (Pc i η) := by
    intro i η hη
    letI a1 : Algebra B (Qk i) := (Subalgebra.inclusion (hBQk i)).toRingHom.toAlgebra
    letI a2 : Algebra (Qk i) (Pc i η) := (Subalgebra.inclusion (hQkPc i η)).toRingHom.toAlgebra
    letI a3 : Algebra B (Pc i η) := (Subalgebra.inclusion (hBPc i η)).toRingHom.toAlgebra
    haveI : IsScalarTower B (Qk i) (Pc i η) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI := hnorm i
    have h2 : EssentiallyEtale (Qk i) (Pc i η) :=
      StrictHenselisationInClosure.essentiallyEtale_localizedAdjoin (Qk i) (fun s hs => hQV s (hQkQ i hs)) hη (Pc i η).val.toRingHom Subtype.val_injective
        (fun a => rfl) (fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.2⟩)
    exact essentiallyEtaleTrans B (Qk i) (Pc i η) (hess i) h2

  let ι' := {p : ι × E // p.2 ∈ T ∧ Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V Q p.2 ∧ ∀ z ∈ cf (minpoly Q p.2), z ∈ Qk p.1}
  letI aBT : Algebra B T := (Subalgebra.inclusion (hBQle.trans hQT)).toRingHom.toAlgebra
  let Rα : ι' → Subalgebra B T := fun p =>
    { carrier := {t | (t : E) ∈ Pc p.1.1 p.1.2}
      mul_mem' := fun ha hb => (Pc _ _).mul_mem ha hb
      add_mem' := fun ha hb => (Pc _ _).add_mem ha hb
      algebraMap_mem' := fun b => hBPc _ _ b.2 }
  refine ⟨hBQle.trans hQT, ⟨fun b hb => ?_⟩, ι', Rα, ?_, fun t => ?_, fun p => ⟨⟨fun r hr => ?_⟩, ?_⟩⟩
  ·
    have h1 : V.valuation ((algebraMap B T b : T) : E) = 1 := valuation_eq_one_of_isUnit_subalgebra V hTV hb
    have h1' : V.valuation (b : E) = 1 := h1
    have hb0 : (b : E) ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1'
    have hu : IsUnit (algebraMap B Q b) :=
      IsUnit.of_mul_eq_one (⟨(b : E)⁻¹, hQdom _ (hBQle b.2) h1'⟩ : Q) (Subtype.ext (mul_inv_cancel₀ hb0))
    exact hlocBQ.map_nonunit _ hu
  ·
    intro p1 p2
    obtain ⟨⟨i1, η1⟩, hT1, hη1, hc1⟩ := p1
    obtain ⟨⟨i2, η2⟩, hT2, hη2, hc2⟩ := p2
    obtain ⟨η, hη, hl1, hl2, c, rfl⟩ := StrictHenselisationInClosure.exists_isHenselRoot_merge hac htriv hQV hQn hη1 hη2
    have hηT : η1 + algebraMap k E c * η2 ∈ T := T.add_mem hT1 (T.mul_mem (T.algebraMap_mem c) hT2)
    obtain ⟨P1, P1', hP1', he1⟩ := hl1 (Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra Q η1)
    obtain ⟨P2, P2', hP2', he2⟩ := hl2 (Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra Q η2)
    let s : Finset E := cf (minpoly Q (η1 + algebraMap k E c * η2)) ∪ cf P1 ∪ cf P1' ∪ cf P2 ∪ cf P2'
    obtain ⟨i0, hi0⟩ := hfin s (by
      intro z hz
      simp only [s, Finset.mem_union] at hz
      rcases hz with (((h | h) | h) | h) | h <;> exact hcfQ _ z h)
    obtain ⟨j, hij, hj⟩ := hdir i0 i1
    obtain ⟨i, hji, hi2⟩ := hdir j i2
    have hsub : ∀ z ∈ s, z ∈ Qk i := fun z hz => hmono j i hji (hmono i0 j hij (hi0 z hz))
    have hs1 : ∀ z ∈ cf (minpoly Q (η1 + algebraMap k E c * η2)), z ∈ Qk i := fun z hz =>
      hsub z (by simp only [s, Finset.mem_union]; tauto)
    refine ⟨⟨(i, η1 + algebraMap k E c * η2), hηT, hη, hs1⟩, ?_, ?_⟩
    · intro t ht
      have ht' : (t : E) ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V (Qk i1) η1 := ht
      have hb : (t : E) ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V (Qk i) η1 := locV_mono_base (hmono i1 i (hj.trans hji)) η1 ht'
      have hη1 : η1 ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V (Qk i) (η1 + algebraMap k E c * η2) := by
        have := hlocV i _ P1 P1' hP1' (fun z hz => hsub z (by simp only [s, Finset.mem_union]; tauto))
          (fun z hz => hsub z (by simp only [s, Finset.mem_union]; tauto))
        rw [← he1] at this
        exact this
      exact Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra_le hη1 hb
    · intro t ht
      have ht' : (t : E) ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V (Qk i2) η2 := ht
      have hb : (t : E) ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V (Qk i) η2 := locV_mono_base (hmono i2 i hi2) η2 ht'
      have hη2 : η2 ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V (Qk i) (η1 + algebraMap k E c * η2) := by
        have := hlocV i _ P2 P2' hP2' (fun z hz => hsub z (by simp only [s, Finset.mem_union]; tauto))
          (fun z hz => hsub z (by simp only [s, Finset.mem_union]; tauto))
        rw [← he2] at this
        exact this
      exact Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra_le hη2 hb
  ·
    obtain ⟨η, hηT, hη, P, P', hP', he⟩ := hcov t t.2
    let s : Finset E := cf (minpoly Q η) ∪ cf P ∪ cf P'
    obtain ⟨i, hi⟩ := hfin s (by
      intro z hz
      simp only [s, Finset.mem_union] at hz
      rcases hz with (h | h) | h <;> exact hcfQ _ z h)
    refine ⟨⟨(i, η), hηT, hη, fun z hz => hi z (by simp only [s, Finset.mem_union]; tauto)⟩, ?_⟩
    show (t : E) ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V (Qk i) η
    rw [he]
    exact hlocV i η P P' hP' (fun z hz => hi z (by simp only [s, Finset.mem_union]; tauto))
      (fun z hz => hi z (by simp only [s, Finset.mem_union]; tauto))
  ·
    have h1 : V.valuation (((r : T) : E)) = 1 := valuation_eq_one_of_isUnit_subalgebra V hTV hr
    have hr0 : ((r : T) : E) ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1
    have hinv : ((r : T) : E)⁻¹ ∈ Pc p.1.1 p.1.2 := Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra r.2 h1
    refine IsUnit.of_mul_eq_one (⟨⟨((r : T) : E)⁻¹, hPcT _ _ p.2.1 hinv⟩, hinv⟩ : Rα p) ?_
    apply Subtype.ext; apply Subtype.ext
    exact mul_inv_cancel₀ hr0
  ·
    letI := (Subalgebra.inclusion (hBPc p.1.1 p.1.2)).toRingHom.toAlgebra
    have h := hessP p.1.1 p.1.2 (hHRs p.1.1 p.1.2 p.2.2.1 p.2.2.2)
    let e : Pc p.1.1 p.1.2 ≃ₐ[B] Rα p :=
      { toFun := fun z => ⟨⟨z, hPcT _ _ p.2.1 z.2⟩, z.2⟩
        invFun := fun r => ⟨((r : T) : E), r.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    exact Curves.Local.Uniformization.essentiallyEtale_of_algEquiv h e

end Trans

end Foliation.AllRanks.Local.Slicing
