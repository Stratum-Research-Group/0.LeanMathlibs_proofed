import Foliation.AllRanks.Local.GradedData.LocalizationInField
import Foliation.Curves.LocalToGlobal.NormalLocalDomainHenselizationExists
import Foliation.Curves.Local.Uniformization.SubalgebraInterField
import Foliation.Algebra.EssentiallyEtaleTrans
import Foliation.Algebra.EssentiallyEtaleNormal

universe u

namespace Foliation.AllRanks.Local.GradedData

open IsLocalRing Curves.LocalToGlobal GradedData Algebra Polynomial

section Generic

variable {P Q H : Type u} [CommRing P] [CommRing Q] [CommRing H]

theorem localIndEtale_of_algEquiv {A B : Type u} [CommRing A] [CommRing B] [Algebra P A] [Algebra P B]
    (h : LocalIndEtale P A) (e : A ≃ₐ[P] B) : LocalIndEtale P B := by
  obtain ⟨hl, ι, Rα, hdir, hcov, hR⟩ := h
  refine ⟨?_, ι, fun i => (Rα i).map e.toAlgHom, ?_, fun r => ?_, fun i => ⟨?_, ?_⟩⟩
  · have : algebraMap P B = (e : A →+* B).comp (algebraMap P A) := by
      ext x; simp
    rw [this]
    exact RingHom.isLocalHom_comp _ _
  · exact hdir.mono_comp _ fun _ _ h => Subalgebra.map_mono h
  · obtain ⟨i, hi⟩ := hcov (e.symm r)
    exact ⟨i, ⟨e.symm r, hi, by simp⟩⟩
  · refine ⟨fun x hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := x.2
    have hu : IsUnit (e.symm (x : B)) := hx.map e.symm
    have hy' : (e.symm (x : B)) = y := by rw [← hyx]; simp
    rw [hy'] at hu
    have hu2 : IsUnit (⟨y, hy⟩ : Rα i) := (hR i).1.map_nonunit _ hu
    have := hu2.map (e.subalgebraMap (Rα i)).toRingEquiv.toRingHom
    convert this using 1
    apply Subtype.ext
    rw [← hyx]
    rfl
  · exact Curves.Local.Uniformization.essentiallyEtale_of_algEquiv (hR i).2 (e.subalgebraMap (Rα i))

theorem localIndEtale_comp [Algebra P Q] [Algebra Q H] [Algebra P H] [IsScalarTower P Q H] (hPQ : EssentiallyEtale P Q)
    (hlPQ : IsLocalHom (algebraMap P Q)) (hQH : LocalIndEtale Q H) : LocalIndEtale P H := by
  obtain ⟨hl, ι, Rα, hdir, hcov, hR⟩ := hQH
  let e : ∀ i, Rα i ≃ₐ[P] (Rα i).restrictScalars P := fun i =>
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨?_, ι, fun i => (Rα i).restrictScalars P, ?_, hcov, fun i => ⟨?_, ?_⟩⟩
  · rw [IsScalarTower.algebraMap_eq P Q H]
    exact RingHom.isLocalHom_comp _ _
  · exact hdir.mono_comp _ fun _ _ h => h
  · refine ⟨fun x hx => ?_⟩
    have h1 : IsUnit ((e i).symm x) := (hR i).1.map_nonunit _ hx
    have h2 := h1.map (e i)
    rwa [AlgEquiv.apply_symm_apply] at h2
  · have h1 : EssentiallyEtale P (Rα i) := essentiallyEtaleTrans P Q (Rα i) hPQ (hR i).2
    exact Curves.Local.Uniformization.essentiallyEtale_of_algEquiv h1 (e i)

end Generic

section Normal

theorem mem_range_of_isIntegral_div {T L : Type u} [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Field L]
    (j : T →+* L) (hj : Function.Injective j) {x : L} {a b : T} (hb : b ≠ 0) (hx : x * j b = j a)
    {q : T[X]} (hq : q.Monic) (hqx : q.eval₂ j x = 0) : ∃ t : T, j t = x := by
  let F := FractionRing T
  let f : F →+* L := IsFractionRing.lift hj
  have hbT : b ∈ nonZeroDivisors T := mem_nonZeroDivisors_of_ne_zero hb
  let y : F := IsLocalization.mk' F a ⟨b, hbT⟩
  have hjb : j b ≠ 0 := fun h => hb (hj (h.trans (_root_.map_zero j).symm))
  have hfa : ∀ c : T, f (algebraMap T F c) = j c := fun c => IsFractionRing.lift_algebraMap hj c
  have hfy : f y = x := by
    have h1 := congrArg f (IsLocalization.mk'_spec F a ⟨b, hbT⟩)
    rw [_root_.map_mul, hfa, hfa] at h1
    exact mul_right_cancel₀ hjb (h1.trans hx.symm)
  have hy : IsIntegral T y := by
    refine ⟨q, hq, ?_⟩
    apply f.injective
    rw [_root_.map_zero, Polynomial.hom_eval₂]
    have : f.comp (algebraMap T F) = j := RingHom.ext hfa
    rw [this, hfy, hqx]
  obtain ⟨t, ht⟩ := (IsIntegrallyClosed.isIntegral_iff (K := F)).1 hy
  exact ⟨t, by rw [← hfa, ht, hfy]⟩

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegrallyClosed_of_div_integral (T : Subalgebra k E)
    (h : ∀ x a b : E, a ∈ T → b ∈ T → b ≠ 0 → x * b = a → IsIntegral T x → x ∈ T) : IsIntegrallyClosed T := by
  rw [isIntegrallyClosed_iff (FractionRing T)]
  intro x hx
  have hinj : Function.Injective (Algebra.ofId T E) := Subtype.val_injective
  let f : FractionRing T →ₐ[T] E := IsFractionRing.liftAlgHom (K := FractionRing T) hinj
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors T) x
  have hb0 : (b : E) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hb (Subtype.ext h0)
  have hfx : f (IsLocalization.mk' (FractionRing T) a ⟨b, hb⟩) * b = a := by
    have h1 := congrArg f (IsLocalization.mk'_spec (FractionRing T) a ⟨b, hb⟩)
    rw [_root_.map_mul, AlgHom.commutes, AlgHom.commutes] at h1
    exact h1
  have hint : IsIntegral T (f (IsLocalization.mk' (FractionRing T) a ⟨b, hb⟩)) := hx.map f
  have hmem := h _ a b a.2 b.2 hb0 hfx hint
  refine ⟨⟨_, hmem⟩, ?_⟩
  apply f.toRingHom.injective
  show f (algebraMap T (FractionRing T) ⟨_, hmem⟩) = f _
  rw [AlgHom.commutes]
  rfl

theorem isIntegrallyClosed_of_localIndEtale {C : Type u} [CommRing C] [IsDomain C] [IsNoetherianRing C]
    [IsIntegrallyClosed C] (R : Subalgebra k E) [Algebra C R] (hind : LocalIndEtale C R) : IsIntegrallyClosed R := by
  classical
  obtain ⟨-, ι, Rα, hdir, hcov, hR⟩ := hind
  refine isIntegrallyClosed_of_div_integral R fun x a b ha hb hb0 hx hint => ?_
  obtain ⟨p, hp, hpx⟩ := hint
  let s : Finset R := insert ⟨a, ha⟩ (insert ⟨b, hb⟩ ((Finset.range (p.natDegree + 1)).image p.coeff))
  haveI : Nonempty ι := ⟨(hcov 0).choose⟩
  obtain ⟨α, hα⟩ := hdir.finset_le (s.image fun r => (hcov r).choose)
  have hmem : ∀ r ∈ s, r ∈ Rα α := fun r hr =>
    hα _ (Finset.mem_image_of_mem _ hr) (hcov r).choose_spec
  have hcoeff : ∀ n, p.coeff n ∈ Rα α := by
    intro n
    by_cases hn : n ≤ p.natDegree
    · exact hmem _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]; exact (Rα α).zero_mem
  have hlift : p ∈ Polynomial.lifts ((Rα α).val : Rα α →+* R) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hcoeff n⟩, rfl⟩
  obtain ⟨q, hqmap, -, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hp
  have hdom : IsDomain (Rα α) := inferInstance
  have hnorm : IsIntegrallyClosed (Rα α) := essentiallyEtaleOverNormalIsNormal C (Rα α) (hR α).2
  let j : Rα α →+* E := (algebraMap R E).comp ((Rα α).val : Rα α →+* R)
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have haα : (⟨a, ha⟩ : R) ∈ Rα α := hmem _ (Finset.mem_insert_self _ _)
  have hbα : (⟨b, hb⟩ : R) ∈ Rα α := hmem _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hbne : (⟨⟨b, hb⟩, hbα⟩ : Rα α) ≠ 0 := fun h0 => hb0 (congrArg (fun w : Rα α => ((w : R) : E)) h0)
  have hqx : q.eval₂ j x = 0 := by
    show q.eval₂ ((algebraMap R E).comp ((Rα α).val : Rα α →+* R)) x = 0
    rw [← Polynomial.eval₂_map, hqmap]
    exact hpx
  obtain ⟨t, ht⟩ := mem_range_of_isIntegral_div j hj hbne (a := ⟨⟨a, ha⟩, haα⟩)
    (show x * j ⟨⟨b, hb⟩, hbα⟩ = j ⟨⟨a, ha⟩, haα⟩ from hx) hq hqx
  rw [← ht]
  exact (t : R).2

end Normal

section Hens

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem henselization_localIndEtale {S C R : Subalgebra k E} {Pm : Set E} (hSC : S ≤ C) (hCR : C ≤ R)
    [IsLocalRing C] [IsIntegrallyClosed C] (hCmax : ∀ c : C, c ∈ maximalIdeal C ↔ (c : E) ∈ Pm)
    (hCfrac : ∀ c ∈ C, ∃ a ∈ S, ∃ b ∈ S, b ∉ Pm ∧ c = a / b) (hH : IsHenselizationAt S R Pm) :
    @LocalIndEtale C R _ _ (Subalgebra.inclusion hCR).toRingHom.toAlgebra ∧
      ∀ x : R, @IsAlgebraic C R _ _ (Subalgebra.inclusion hCR).toRingHom.toAlgebra x := by
  classical
  obtain ⟨-, ⟨hHLR, hPm⟩, hUPR⟩ := hH
  letI iCR : Algebra C R := (Subalgebra.inclusion hCR).toRingHom.toAlgebra
  obtain ⟨H, iH, aCH, ⟨hHL, hlocCH, hUP⟩, hdom, halg, hinjH, hind⟩ := Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds k C
  letI akH : Algebra k H := ((algebraMap C H).comp (algebraMap k C)).toAlgebra
  haveI tkCH : IsScalarTower k C H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI tkCR : IsScalarTower k C R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hlocCR : IsLocalHom (algebraMap C R) :=
    ⟨fun c hc => by
      by_contra hcu
      have h1 : (c : E) ∈ Pm := (hCmax c).1 (by rw [mem_maximalIdeal, mem_nonunits_iff]; exact hcu)
      exact ((isUnit_iff_not_mem_Pm hPm _).1 hc) h1⟩

  obtain ⟨ψ, hψloc, -⟩ := hUP R hlocCR

  let φS : S →ₐ[k] H :=
    { toRingHom := (algebraMap C H).comp (Subalgebra.inclusion hSC).toRingHom
      commutes' := fun _ => rfl }
  have hφS : ∀ s : S, ((s : E) ∈ Pm → φS s ∈ maximalIdeal H) ∧ ((s : E) ∉ Pm → IsUnit (φS s)) := by
    intro s
    constructor
    · intro hs
      have hc : Subalgebra.inclusion hSC s ∈ maximalIdeal C := (hCmax _).2 hs
      rw [mem_maximalIdeal, mem_nonunits_iff] at hc ⊢
      exact fun hu => hc ((hlocCH).map_nonunit _ hu)
    · intro hs
      have hc : IsUnit (Subalgebra.inclusion hSC s) := by
        by_contra hc
        exact hs ((hCmax _).1 (by rw [mem_maximalIdeal, mem_nonunits_iff]; exact hc))
      exact hc.map (algebraMap C H)
  obtain ⟨ψ', ⟨hψ'P, hψ'S⟩, -⟩ := hUPR H φS hφS
  have hψ'C : ∀ c : C, ψ' (algebraMap C R c) = algebraMap C H c := by
    intro c
    obtain ⟨a, ha, b, hb, hbP, hcab⟩ := hCfrac c c.2
    have hb0 : b ≠ 0 := ne_zero_of_not_mem_Pm hPm hbP
    have hcb : algebraMap C R c * ⟨b, hSC.trans hCR hb⟩ = ⟨a, hSC.trans hCR ha⟩ :=
      Subtype.ext (by show (c : E) * b = a; rw [hcab, div_mul_cancel₀ _ hb0])
    have hcbC : c * ⟨b, hSC hb⟩ = ⟨a, hSC ha⟩ :=
      Subtype.ext (by show (c : E) * b = a; rw [hcab, div_mul_cancel₀ _ hb0])
    have e1 := congrArg ψ' hcb
    rw [_root_.map_mul, hψ'S ⟨b, hb⟩ ⟨b, hSC.trans hCR hb⟩ rfl, hψ'S ⟨a, ha⟩ ⟨a, hSC.trans hCR ha⟩ rfl] at e1
    have e2 := congrArg (algebraMap C H) hcbC
    rw [_root_.map_mul] at e2
    have hbu : IsUnit (φS ⟨b, hb⟩) := (hφS ⟨b, hb⟩).2 hbP
    have e3 : ψ' (algebraMap C R c) * φS ⟨b, hb⟩ = algebraMap C H c * φS ⟨b, hb⟩ := by
      rw [e1]; exact e2.symm
    exact hbu.mul_left_inj.1 e3
  let ψ'C : R →ₐ[C] H := { ψ' with commutes' := hψ'C }
  have hψ'loc : IsLocalHom (ψ'C : R →+* H) :=
    ⟨fun x hx => by
      by_contra hxu
      have h1 : (x : E) ∈ Pm := (hPm x).1 (by rwa [mem_maximalIdeal, mem_nonunits_iff])
      have h2 := hψ'P x h1
      rw [mem_maximalIdeal, mem_nonunits_iff] at h2
      exact h2 hx⟩

  have h1 : ψ'C.comp ψ = AlgHom.id C H := by
    obtain ⟨χ, -, huq⟩ := hUP H hlocCH
    have hc1 : IsLocalHom ((ψ'C.comp ψ : H →ₐ[C] H) : H →+* H) := by
      show IsLocalHom ((ψ'C : R →+* H).comp (ψ : H →+* R))
      exact RingHom.isLocalHom_comp _ _
    have hc2 : IsLocalHom ((AlgHom.id C H : H →ₐ[C] H) : H →+* H) := ⟨fun _ h => h⟩
    exact (huq _ hc1).trans (huq _ hc2).symm

  have h2 : (ψ.restrictScalars k).comp ψ' = AlgHom.id k R := by
    have hSR : S ≤ R := hSC.trans hCR
    let φR : S →ₐ[k] R := Subalgebra.inclusion hSR
    have hφR : ∀ s : S, ((s : E) ∈ Pm → φR s ∈ maximalIdeal R) ∧ ((s : E) ∉ Pm → IsUnit (φR s)) :=
      fun s => ⟨fun hs => (hPm _).2 hs, fun hs => (isUnit_iff_not_mem_Pm hPm _).2 hs⟩
    obtain ⟨χ, -, huq⟩ := hUPR R φR hφR
    have c1 : (∀ h : R, (h : E) ∈ Pm → (ψ.restrictScalars k).comp ψ' h ∈ maximalIdeal R) ∧
        ∀ (s : S) (h : R), (s : E) = h → (ψ.restrictScalars k).comp ψ' h = φR s := by
      refine ⟨fun h hh => ?_, fun s h hsh => ?_⟩
      · have := hψ'P h hh
        rw [mem_maximalIdeal, mem_nonunits_iff] at this ⊢
        exact fun hu => this (hψloc.map_nonunit _ hu)
      · show ψ (ψ' h) = φR s
        rw [hψ'S s h hsh]
        show ψ (algebraMap C H (Subalgebra.inclusion hSC s)) = φR s
        rw [AlgHom.commutes]
        exact Subtype.ext rfl
    have c2 : (∀ h : R, (h : E) ∈ Pm → AlgHom.id k R h ∈ maximalIdeal R) ∧
        ∀ (s : S) (h : R), (s : E) = h → AlgHom.id k R h = φR s :=
      ⟨fun h hh => (hPm h).2 hh, fun s h hsh => Subtype.ext hsh.symm⟩
    exact (huq _ c1).trans (huq _ c2).symm
  let e : H ≃ₐ[C] R := AlgEquiv.ofAlgHom ψ ψ'C
    (AlgHom.ext fun x => congrArg (fun f : R →ₐ[k] R => f x) h2)
    h1
  refine ⟨localIndEtale_of_algEquiv hind e, fun x => ?_⟩
  have := (halg.isAlgebraic (e.symm x)).algHom e.toAlgHom
  simpa using this

end Hens

end Foliation.AllRanks.Local.GradedData
