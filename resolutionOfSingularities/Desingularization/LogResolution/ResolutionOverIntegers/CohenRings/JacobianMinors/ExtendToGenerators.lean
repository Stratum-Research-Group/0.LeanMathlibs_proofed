import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.GeneratorsModuloHeight
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
namespace CotangentIndependence

open IsLocalRing

universe u

theorem span_eq_maximalIdeal_of_span_toCotangent_eq_top {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {ι : Type*}
    (y : ι → maximalIdeal R)
    (htop : Submodule.span (ResidueField R) (Set.range fun i => (maximalIdeal R).toCotangent (y i)) = ⊤) :
    Ideal.span (Set.range fun i => (y i : R)) = maximalIdeal R := by
  rw [show (Set.range fun i => (maximalIdeal R).toCotangent (y i)) =
    (maximalIdeal R).toCotangent '' Set.range y from (Set.range_comp _ _),
    CotangentSpace.span_image_eq_top_iff] at htop
  have h := congrArg (Submodule.map (maximalIdeal R).subtype) htop
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  exact h

theorem exists_extend_to_generators_card_le_height {A : Type u} [CommRing A] [IsNoetherianRing A] (Q : Ideal A) [Q.IsPrime]
    [hreg : IsRegularLocalRing (Localization.AtPrime Q)] {c : ℕ} (G : Fin c → A) (hG : ∀ k, G k ∈ Q)
    (hI : ∀ (l : Fin c → A) (h : A), h ∉ Q → h * ∑ k, l k * G k ∈ Q ^ 2 → ∀ k, l k ∈ Q) :
    ∃ (a : ℕ) (z : Fin a → A), (∀ j, z j ∈ Q) ∧ ((c + a : ℕ) : ℕ∞) ≤ Q.height ∧
      ∃ g ∉ Q, ∀ q ∈ Q, g * q ∈ Ideal.span (Set.range (Sum.elim G z)) := by
  classical
  have hLI := linearIndependent_cotangentClass_of_forall_mem Q G hG hI
  let W : Submodule (ResidueField (Localization.AtPrime Q)) (CotangentSpace (Localization.AtPrime Q)) :=
    Submodule.span _ (Set.range fun i => cotangentClass Q (G i) (hG i))
  let T : Set (CotangentSpace (Localization.AtPrime Q)) := Set.range fun q : Q => cotangentClass Q q q.2
  have hT : Submodule.span (ResidueField (Localization.AtPrime Q)) T = ⊤ := by
    have e : T = (maximalIdeal (Localization.AtPrime Q)).toCotangent '' Set.range
        (fun q : Q => (⟨algebraMap A _ q, algebraMap_mem_maximalIdeal Q q q.2⟩ : maximalIdeal (Localization.AtPrime Q))) := by
      rw [← Set.range_comp]; rfl
    rw [e, CotangentSpace.span_image_eq_top_iff]
    apply Submodule.map_injective_of_injective (maximalIdeal (Localization.AtPrime Q)).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    refine Eq.trans ?_ Localization.AtPrime.map_eq_maximalIdeal
    unfold Ideal.map
    congr 1
    ext x; simp
  have hTq : Submodule.span (ResidueField (Localization.AtPrime Q)) (W.mkQ '' T) = ⊤ := by
    rw [Submodule.span_image, hT, Submodule.map_top, Submodule.range_mkQ]
  obtain ⟨b, hbT, hbspan, hbli⟩ := exists_linearIndependent (ResidueField (Localization.AtPrime Q)) (W.mkQ '' T)
  rw [hTq] at hbspan
  have hbfin : b.Finite := hbli.setFinite
  have := hbfin.fintype
  have hcardb : Fintype.card b = Module.finrank (ResidueField (Localization.AtPrime Q)) (CotangentSpace (Localization.AtPrime Q) ⧸ W) := by
    have h := finrank_span_set_eq_card hbli
    rw [hbspan, finrank_top] at h
    rw [h, Set.toFinset_card]
  have hW : Module.finrank (ResidueField (Localization.AtPrime Q)) W = c := by
    rw [finrank_span_eq_card hLI, Fintype.card_fin]
  have hV : (Module.finrank (ResidueField (Localization.AtPrime Q)) (CotangentSpace (Localization.AtPrime Q)) : ℕ∞)
      = Q.height := by
    have h1 := hreg.spanFinrank_maximalIdeal
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,
      spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h1
    exact_mod_cast h1
  have hsum := Submodule.finrank_quotient_add_finrank W
  have hz : ∀ v ∈ b, ∃ q : Q, W.mkQ (cotangentClass Q q q.2) = v := by
    intro v hv
    obtain ⟨t, ⟨q, rfl⟩, rfl⟩ := hbT hv
    exact ⟨q, rfl⟩
  choose! zq hzq using hz
  let e := Fintype.equivFin b
  let z : Fin (Fintype.card b) → A := fun j => (zq (e.symm j).1 : A)
  have hzQ : ∀ j, z j ∈ Q := fun j => (zq (e.symm j).1).2
  have hyQ : ∀ i, Sum.elim G z i ∈ Q := by
    rintro (i | j)
    · exact hG i
    · exact hzQ j
  refine ⟨Fintype.card b, z, hzQ, ?_, ?_⟩
  · rw [← hV, ← hsum, hcardb, hW, add_comm]
  · let y : Fin c ⊕ Fin (Fintype.card b) → maximalIdeal (Localization.AtPrime Q) :=
      fun i => ⟨algebraMap A _ (Sum.elim G z i), algebraMap_mem_maximalIdeal Q _ (hyQ i)⟩
    have hS : Submodule.span (ResidueField (Localization.AtPrime Q))
        (Set.range fun i => (maximalIdeal (Localization.AtPrime Q)).toCotangent (y i)) = ⊤ := by
      have hWLeSpan : W ≤ Submodule.span (ResidueField (Localization.AtPrime Q))
          (Set.range fun i => (maximalIdeal (Localization.AtPrime Q)).toCotangent (y i)) :=
        Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      have hmap : Submodule.map W.mkQ (Submodule.span (ResidueField (Localization.AtPrime Q))
          (Set.range fun i => (maximalIdeal (Localization.AtPrime Q)).toCotangent (y i))) = ⊤ := by
        rw [eq_top_iff, ← hbspan, Submodule.span_le]
        intro v hv
        have hv' : W.mkQ ((maximalIdeal (Localization.AtPrime Q)).toCotangent (y (Sum.inr (e ⟨v, hv⟩)))) = v := by
          change W.mkQ (cotangentClass Q (zq (e.symm (e ⟨v, hv⟩)).1 : A) (zq (e.symm (e ⟨v, hv⟩)).1).2) = v
          simp only [Equiv.symm_apply_apply]
          exact hzq v hv
        rw [← hv']
        exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩)
      have h := Submodule.comap_map_mkQ W (Submodule.span (ResidueField (Localization.AtPrime Q))
          (Set.range fun i => (maximalIdeal (Localization.AtPrime Q)).toCotangent (y i)))
      rw [hmap, Submodule.comap_top, sup_eq_right.2 hWLeSpan] at h
      exact h.symm
    have hspan := span_eq_maximalIdeal_of_span_toCotangent_eq_top y hS
    apply exists_notMem_forall_mul_mem Q
    intro q hq
    have hq1 : algebraMap A (Localization.AtPrime Q) q ∈
        (Ideal.span (Set.range (Sum.elim G z))).map (algebraMap A _) := by
      rw [Ideal.map_span, ← Set.range_comp]
      have h : (Set.range fun i => ((y i : maximalIdeal _) : Localization.AtPrime Q)) =
          Set.range (algebraMap A _ ∘ Sum.elim G z) := rfl
      rw [← h, hspan]; exact algebraMap_mem_maximalIdeal Q q hq
    obtain ⟨⟨x, s⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl _).1 hq1
    rw [← map_mul, IsLocalization.eq_iff_exists Q.primeCompl] at hx
    obtain ⟨d, hd⟩ := hx
    refine ⟨d * s, Q.primeCompl.mul_mem d.2 s.2, ?_⟩
    have h : (d : A) * s * q = d * x := by rw [← hd]; ring
    rw [h]; exact Ideal.mul_mem_left _ _ x.2

end CotangentIndependence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
