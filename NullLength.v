(** * Composites of null maps, and the length of a type

    Lemmas 9.2 and 9.3 of the Adams spectral sequence paper (numbers as of
    Dec 28, 2026): composites of F_2-null maps into K(G, i) and into a truncated
    type are null.  The filtration bound (Theorem 9.5) and the convergence theorem
    rest on them.  Nothing here uses the Serre spectral sequence, cup products or
    Steenrod squares.

    Both lemmas are instances of [len_fiberseq]: lengths add along fiber sequences.

    Differences from the paper:
    - [k] is an arbitrary abelian group; in the paper it is F_2.
    - "Null" always means null in all degrees [<= n], for a fixed [n].
    - In Lemma 9.3 ([len_ptr_finite]) the lowest homotopy group is in degree >= 2.

    Checked with Rocq 9.2.1 and Coq-HoTT 8716247 (Dec 21, 2026):
      rocq c -noinit -indices-matter -R <Coq-HoTT>/theories HoTT NullLength.v
    No admits; the only axioms are those of the library (univalence, funext and
    its higher inductive types). *)

From HoTT Require Import Basics Types.
From HoTT.WildCat Require Import Core Equiv PointedCat.
Require Import HoTT.Pointed.
Require Import HoTT.Truncations.Core HoTT.Truncations.Connectedness.
Require Import HoTT.Modalities.Identity HoTT.Modalities.ReflectiveSubuniverse.
Require Import HoTT.Spaces.Nat.Core.
Require Import HoTT.Algebra.Groups.Group HoTT.Algebra.AbGroups.AbelianGroup
  HoTT.Algebra.AbGroups.Biproduct.
Require Import HoTT.Homotopy.HomotopyGroup HoTT.Homotopy.ExactSequence
  HoTT.Homotopy.EMSpace.
Require Import HoTT.Algebra.AbSES.Core HoTT.Algebra.AbSES.Classification.
Require Import HoTT.Colimits.Quotient HoTT.Spaces.Int HoTT.Spaces.Finite.Fin
  HoTT.Spaces.Finite.Finite.
Require Import HoTT.Algebra.Groups.Subgroup HoTT.Algebra.Groups.QuotientGroup
  HoTT.Algebra.AbGroups.Z HoTT.Algebra.AbGroups.Cyclic.

Local Open Scope pointed_scope.
Local Open Scope nat_scope.

(** ** Lifting along a fiber sequence *)

Definition lift_exact {F X Y A : pType} (i : F ->* X) (f : X ->* Y)
  `{IsExact purely F X Y i f} (g : A ->* X) (p : f o* g ==* pconst)
  : { g' : A ->* F & i o* g' ==* g }.
Proof.
  exists (pequiv_cxfib^-1* o* cxfib p).
  refine (_ @* pfib_cxfib p).
  refine ((pmap_compose_assoc _ _ _)^* @* _).
  apply pmap_prewhisker.
  refine (pmap_prewhisker _ (pfib_cxfib cx_isexact)^* @* _).
  refine (pmap_compose_assoc _ _ _ @* _).
  refine (pmap_postwhisker _ (peisretr pequiv_cxfib) @* _).
  apply pmap_precompose_idmap.
Defined.

(** ** Null maps and Adams filtration *)

(** Every map into [Y] becomes merely null after precomposition with [h]. *)
Definition NullTo (Y : pType) {A B : pType} (h : A ->* B) : Type
  := forall x : B ->* Y, merely (x o* h ==* pconst).

(** [h] is zero on reduced cohomology with coefficients in [k], in degrees [<= n]. *)
Definition IsNull (k : AbGroup) (n : nat) {A B : pType} (h : A ->* B) : Type
  := forall i : nat, i <= n -> NullTo K(k, i) h.

Section Length.
  Context `{Univalence} (k : AbGroup) (n : nat).

  (** [h] has Adams filtration at least [r]: it factors through [r] null maps. *)
  Fixpoint Filt (r : nat) {A B : pType} (h : A ->* B) : Type
    := match r with
       | O => Unit
       | S r' => { C : pType & { f : C ->* B & { g : A ->* C
                   & (IsNull k n f * Filt r' g * (h ==* f o* g))%type }}}
       end.

  Definition filt_split (a b : nat) {A B : pType} (h : A ->* B)
    (H1 : Filt (b + a) h)
    : { C : pType & { f : C ->* B & { g : A ->* C
        & (Filt b f * Filt a g * (h ==* f o* g))%type }}}.
  Proof.
    induction b as [|b IHb] in A, B, h, H1 |- *.
    - exists B, pmap_idmap, h.
      exact (tt, H1, (pmap_postcompose_idmap h)^*).
    - destruct H1 as [C1 [f1 [g1 [[N1 Hg1] q1]]]].
      destruct (IHb _ _ g1 Hg1) as [C [f [g [[Hf Hg] q]]]].
      exists C, (f1 o* f), g.
      refine (_, Hg, _).
      + exists C1, f1, f.
        exact (N1, Hf, reflexivity _).
      + exact (q1 @* pmap_postwhisker f1 q @* (pmap_compose_assoc _ _ _)^*).
  Defined.

  (** [T] has length at most [r]: every map into [T] becomes null after
      precomposition with a map of Adams filtration at least [r]. *)
  Definition Len (r : nat) (T : pType) : Type
    := forall (A B : pType) (h : A ->* B), Filt r h -> NullTo T h.

  #[export] Instance ishprop_len r T : IsHProp (Len r T) := _.

  Definition len_contr (T : pType) `{Contr T} : Len 0 T.
  Proof.
    intros A B h _ x.
    apply tr.
    srapply Build_pHomotopy.
    - intro a; apply path_contr.
    - apply path_contr.
  Defined.

  Definition len_equiv {r : nat} {T T' : pType} (e : T <~>* T') (l : Len r T)
    : Len r T'.
  Proof.
    intros A B h Hh x.
    pose proof (m := l A B h Hh (e^-1* o* x)).
    strip_truncations; apply tr.
    refine ((pmap_postcompose_idmap _)^* @* _).
    refine (pmap_prewhisker _ (peisretr e)^* @* _).
    refine (pmap_compose_assoc _ _ _ @* _).
    refine (pmap_postwhisker e ((pmap_compose_assoc _ _ _)^* @* m) @* _).
    apply precompose_pconst.
  Defined.

  (** *** Main lemma: lengths add along fiber sequences *)
  Theorem len_fiberseq {a b : nat} {F T Y : pType} (i : F ->* T) (p : T ->* Y)
    `{IsExact purely F T Y i p} (lF : Len a F) (lY : Len b Y)
    : Len (b + a) T.
  Proof.
    intros A B h Hh x.
    destruct (filt_split a b h Hh) as [C [f [g [[Hf Hg] q]]]].
    pose proof (m := lY C B f Hf (p o* x)); strip_truncations.
    destruct (lift_exact i p (x o* f) ((pmap_compose_assoc _ _ _)^* @* m))
      as [y s].
    pose proof (m' := lF A C g Hg y); strip_truncations.
    apply tr.
    refine (pmap_postwhisker x q @* _).
    refine ((pmap_compose_assoc _ _ _)^* @* _).
    refine (pmap_prewhisker g s^* @* _).
    refine (pmap_compose_assoc _ _ _ @* _).
    refine (pmap_postwhisker i m' @* _).
    apply precompose_pconst.
  Defined.

End Length.

(** ** Eilenberg-Mac Lane spaces (Lemma 9.2) *)

Definition em_iso `{Univalence} (i : nat) {G G' : AbGroup}
  (phi : GroupIsomorphism G G')
  : K(G, i.+1) <~>* K(G', i.+1)
  := emap (K' i.+1)
       (Build_GroupIsomorphism _ _ (grp_iso_homo _ _ phi) (isequiv_group_iso _ _ phi)
         : @CatEquiv Group _ _ _ _ _ (abgroup_group G) (abgroup_group G')).

Section EM.
  Context `{Univalence} (k : AbGroup) (n : nat).

  (** [K(-, i.+1)] applied to the two maps of a short exact sequence. *)
  Definition em_incl (i : nat) {B A : AbGroup} (E : AbSES B A)
    : K(A, i.+1) ->* K(E, i.+1)
    := fmap (K' i.+1) (a := abgroup_group A) (b := abgroup_group E) (inclusion E).

  Definition em_proj (i : nat) {B A : AbGroup} (E : AbSES B A)
    : K(E, i.+1) ->* K(B, i.+1)
    := fmap (K' i.+1) (a := abgroup_group E) (b := abgroup_group B) (projection E).

  #[export] Instance isexact_em (i : nat) {B A : AbGroup} (E : AbSES B A)
    : IsExact purely (em_incl i E) (em_proj i E)
    := isexact_em_abses i E.

  Definition len_em (i : nat) (Hi : i <= n) : Len k n 1 K(k, i).
  Proof.
    intros A B h [C [f [g [[Nf _] q]]]] x.
    pose proof (m := Nf i Hi x); strip_truncations; apply tr.
    refine (pmap_postwhisker x q @* _).
    refine ((pmap_compose_assoc _ _ _)^* @* _).
    exact (pmap_prewhisker g m @* postcompose_pconst g).
  Defined.

  Definition contr_em (G : AbGroup) `{Contr G} (i : nat) : Contr K(G, i.+1).
  Proof.
    assert (p : @pmap_idmap K(G, i.+1) = pconst).
    { apply (equiv_inj (equiv_em_fmap G G i)^-1).
      apply equiv_path_grouphomomorphism; intro x; apply path_contr. }
    apply (Build_Contr _ (point _)); intro x.
    exact (ap (fun f : K(G, i.+1) ->* K(G, i.+1) => f x) p)^.
  Defined.

  (** A map into [K(Q1 + Q2, i.+1)] is null if both components are. *)
  Definition null_em_biprod {Q1 Q2 : AbGroup} (i : nat) {A : pType}
    (y : A ->* K(ab_biprod Q1 Q2, i.+1))
    (m1 : fmap (K' i.+1) (@ab_biprod_pr1 Q1 Q2) o* y ==* pconst)
    (m2 : fmap (K' i.+1) (@ab_biprod_pr2 Q1 Q2) o* y ==* pconst)
    : y ==* pconst.
  Proof.
    pose (E := point (AbSES Q2 Q1)).
    destruct (lift_exact (em_incl i E) (em_proj i E) y m2) as [y' s].
    assert (u : fmap (K' i.+1) (@ab_biprod_pr1 Q1 Q2) o* em_incl i E
                ==* pmap_idmap).
    { transitivity (fmap (K' i.+1) (@ab_biprod_pr1 Q1 Q2 $o @ab_biprod_inl Q1 Q2)).
      - symmetry; exact (fmap_comp (K' i.+1) _ _).
      - transitivity (fmap (K' i.+1) (Id (Q1 : Group))).
        + refine (fmap2 (K' i.+1) (f := @ab_biprod_pr1 Q1 Q2 $o @ab_biprod_inl Q1 Q2)
                    (g := Id (Q1 : Group)) _).
          intro x; reflexivity.
        + exact (fmap_id (K' i.+1) _). }
    assert (t : y' ==* pconst).
    { refine ((pmap_postcompose_idmap y')^* @* _).
      refine (pmap_prewhisker y' u^* @* _).
      refine (pmap_compose_assoc _ _ _ @* _).
      exact (pmap_postwhisker _ s @* m1). }
    refine (s^* @* pmap_postwhisker _ t @* precompose_pconst _).
  Defined.

  Definition len_em_biprod {Q1 Q2 : AbGroup} (r i : nat)
    (l1 : Len k n r K(Q1, i.+1)) (l2 : Len k n r K(Q2, i.+1))
    : Len k n r K(ab_biprod Q1 Q2, i.+1).
  Proof.
    intros A B h Hh x.
    pose proof (m1 := l1 A B h Hh (fmap (K' i.+1) ab_biprod_pr1 o* x)).
    pose proof (m2 := l2 A B h Hh (fmap (K' i.+1) ab_biprod_pr2 o* x)).
    strip_truncations; apply tr.
    apply null_em_biprod.
    - exact ((pmap_compose_assoc _ _ _)^* @* m1).
    - exact ((pmap_compose_assoc _ _ _)^* @* m2).
  Defined.

  (** The finite power [k^d]. *)
  Fixpoint ab_power (d : nat) : AbGroup
    := match d with
       | O => abgroup_trivial
       | S d' => ab_biprod k (ab_power d')
       end.

  Definition len_em_power (d i : nat) (Hi : i.+1 <= n)
    : Len k n 1 K(ab_power d, i.+1).
  Proof.
    induction d as [|d IHd].
    - intros A B h _ x.
      pose (contr_em (ab_power 0) i).
      apply tr; srapply Build_pHomotopy.
      1: intro a; apply path_contr.
      apply path_contr.
    - exact (len_em_biprod 1 i (len_em i.+1 Hi) IHd).
  Defined.

  (** [G] has a filtration of length [e] whose quotients are finite powers of [k]. *)
  Fixpoint GrpLen (e : nat) (G : AbGroup) : Type
    := match e with
       | O => Contr G
       | S e' => merely { G' : AbGroup & { d : nat & { E : AbSES (ab_power d) G'
                   & (GroupIsomorphism E G * GrpLen e' G')%type }}}
       end.

  (** Lemma 9.2: if [G] has a filtration of length [e], then every composite of
      [e] null maps becomes null after any map to [K(G, i)]. *)
  Theorem len_em_grplen (e : nat) (G : AbGroup) (i : nat) (Hi : i.+1 <= n)
    (HG : GrpLen e G)
    : Len k n e K(G, i.+1).
  Proof.
    induction e as [|e IHe] in G, HG |- *.
    - pose (c := HG : Contr G).
      exact (len_contr k n _ (Contr0 := contr_em G i)).
    - cbn in HG; strip_truncations.
      destruct HG as [G' [d [E [phi HG']]]].
      apply (len_equiv k n (em_iso i phi)).
      exact (len_fiberseq k n (a := e) (b := 1) (em_incl i E) (em_proj i E)
               (IHe G' HG') (len_em_power d i Hi)).
  Defined.

  Definition grplen_iso {e : nat} {G G' : AbGroup} (phi : GroupIsomorphism G G')
    (l : GrpLen e G)
    : GrpLen e G'.
  Proof.
    destruct e as [|e].
    - exact (contr_equiv' G phi (Contr0 := l)).
    - cbn in l |- *; strip_truncations; apply tr.
      destruct l as [G0 [d [E [psi l]]]].
      exists G0, d, E.
      exact (grp_iso_compose phi psi, l).
  Defined.

End EM.

(** ** Finite groups killed by a power of 2 (for Lemma 9.3) *)

(** The generator of [Z/2].  The library's [cyclic_in] lives in the lowest universe,
    which would force the groups below into it as well.  The universe annotations on
    this and the next two statements avoid that. *)
Definition cyclic2_one@{u v} : cyclic@{u v} 2
  := grp_quotient_map (N := ab_image (ab_mul (A:=abgroup_Z) 2%nat)) 1%int.

Definition cyclic2_one_double@{u v +}
  : sg_op cyclic2_one@{u v} cyclic2_one@{u v} = mon_unit
  := grp_quotient_map_trivial (ab_image (ab_mul (A:=abgroup_Z) 2%nat))
       (1 + 1)%int (tr (1%int; idpath)).

(** Every element of [Z/2] is [0] or [1]. *)
Definition cyclic2_cases@{u v +} (c : cyclic@{u v} 2)
  : merely ((c = mon_unit) + (c = cyclic2_one)).
Proof.
  revert c; rapply Quotient_ind_hprop.
  snapply int_ind_sint.
  - exact (tr (inl idpath)).
  - intro z; apply Trunc_functor; intros [p|p].
    + right; exact (ap (sg_op cyclic2_one) p @ grp_unit_r _).
    + left; exact (ap (sg_op cyclic2_one) p @ cyclic2_one_double).
  - intro z; apply Trunc_functor; intros [p|p].
    + right; exact (ap (sg_op (inv cyclic2_one)) p @ grp_unit_r _
                      @ (grp_moveL_1V cyclic2_one_double)^).
    + left; exact (ap (sg_op (inv cyclic2_one)) p @ grp_inv_l _).
Defined.

Section Elementary.
  Context {V : AbGroup} (HV : forall x : V, ab_mul 2 x = mon_unit).

  (** The map [Z/2 -> V] sending [1] to [v]. *)
  Definition cyclic2_rec (v : V) : cyclic 2 $-> V.
  Proof.
    snapply (quotient_abgroup_rec _ _ (grp_pow_homo v)).
    intro z; apply Trunc_rec; intros [y p]; destruct p.
    exact (ab_mul_natural (grp_pow_homo v) 2 y @ HV _).
  Defined.

  (** The map [Z/2 + W -> V] given by [v] and [f : W -> V]. *)
  Definition cyclic2_extend {W : AbGroup} (f : W $-> V) (v : V)
    : ab_biprod (cyclic 2) W $-> V
    := ab_biprod_rec (cyclic2_rec v) f.

  Definition cyclic2_extend_0 {W : AbGroup} (f : W $-> V) (v : V) (w : W)
    : cyclic2_extend f v (mon_unit, w) = f w
    := grp_unit_l (f w).

  Definition cyclic2_extend_1 {W : AbGroup} (f : W $-> V) (v : V) (w : W)
    : cyclic2_extend f v (cyclic2_one, w) = sg_op v (f w)
    := ap (fun t => sg_op t (f w)) (grp_unit_r v).

  (** If [f] is an embedding and [v] is not in its image, this is an embedding. *)
  Definition isembedding_cyclic2_extend {W : AbGroup} (f : W $-> V)
    `{IsEmbedding f} (v : V) (nv : ~ hfiber f v)
    : IsEmbedding (cyclic2_extend f v).
  Proof.
    apply isembedding_istrivial_kernel.
    intros [c w] p; pose proof (m := cyclic2_cases c); strip_truncations.
    destruct m as [q|q]; destruct q^%path.
    - refine (path_prod' idpath (istrivial_kernel_isembedding f _ w _)).
      exact ((cyclic2_extend_0 f v w)^ @ p).
    - refine (Empty_rec (nv (inv w; grp_homo_inv f w @ _))).
      exact (grp_moveL_1V ((cyclic2_extend_1 f v w)^ @ p))^.
  Defined.

  Definition decidable_cyclic2_extend {W : AbGroup} (f : W $-> V)
    (df : forall y, Decidable (hfiber f y)) (v y : V)
    : Decidable (hfiber (cyclic2_extend f v) y).
  Proof.
    destruct (df y) as [[w p]|n0].
    1: exact (inl ((mon_unit, w); cyclic2_extend_0 f v w @ p)).
    destruct (df (sg_op (inv v) y)) as [[w p]|n1].
    1: exact (inl ((cyclic2_one, w); cyclic2_extend_1 f v w @ (grp_moveL_Mg p^)^)).
    right; intros [[c w] p]; pose proof (m := cyclic2_cases c); strip_truncations.
    destruct m as [q|q]; destruct q^%path.
    - exact (n0 (w; (cyclic2_extend_0 f v w)^ @ p)).
    - exact (n1 (w; grp_moveL_Vg ((cyclic2_extend_1 f v w)^ @ p))).
  Defined.

  (** Finitely many elements of [V] lie in the image of an embedding of a finite
      power of [Z/2]: go through them, adding each one not yet in the image. *)
  Definition embedded_power `{DecidablePaths V} (n : nat) (g : Fin n -> V)
    : merely { d : nat & { f : ab_power (cyclic 2) d $-> V
        & (IsEmbedding f * (forall y, Decidable (hfiber f y))
           * (forall i, hfiber f (g i)))%type }}.
  Proof.
    induction n as [|n IHn].
    - apply tr; exists 0, grp_homo_const.
      split; [split|].
      + apply isembedding_istrivial_kernel; intros [] _; reflexivity.
      + intro y; destruct (dec (mon_unit = y)) as [p|np].
        * exact (inl (tt; p)).
        * exact (inr (fun x => np x.2)).
      + intros [].
    - pose proof (m := IHn (g o inl)); strip_truncations; apply tr.
      destruct m as [d [f [[ef df] hf]]].
      destruct (df (g (inr tt))) as [h|nh].
      + exists d, f; refine (ef, df, _).
        intros [i|[]]; [exact (hf i) | exact h].
      + exists d.+1, (cyclic2_extend f (g (inr tt))).
        refine (isembedding_cyclic2_extend f _ nh, decidable_cyclic2_extend f df _, _).
        intros [i|[]].
        * exact ((mon_unit, (hf i).1); cyclic2_extend_0 f _ _ @ (hf i).2).
        * refine ((cyclic2_one, mon_unit); cyclic2_extend_1 f _ _ @ _).
          exact (ap (sg_op _) (grp_homo_unit f) @ grp_unit_r _).
  Defined.

  (** A finite abelian group [V] with [2 V = 0] is a finite power of [Z/2]. *)
  Definition finite_elementary `{Funext} `{Finite V}
    : merely { d : nat & GroupIsomorphism V (ab_power (cyclic 2) d) }.
  Proof.
    pose proof (e := merely_equiv_fin V); strip_truncations.
    pose proof (m := embedded_power (fcard V) e^-1); strip_truncations; apply tr.
    destruct m as [d [f [[ef _] hf]]].
    exists d; apply grp_iso_inverse.
    snapply (Build_GroupIsomorphism _ _ f).
    apply isequiv_surj_emb; [ | exact ef].
    intro y; rapply contr_inhabited_hprop; apply tr.
    exact (transport (hfiber f) (eissect e y) (hf (e y))).
  Defined.

End Elementary.

(** A finite abelian group [G] with [2^e G = 0] has a filtration of length [e], by the
    subgroups [2^l G], whose quotients are finite powers of [Z/2].  This gives the
    hypotheses of [len_em_grplen] and [len_truncated] for [k := cyclic 2]. *)
Theorem grplen_finite `{Univalence} (e : nat) (G : AbGroup) `{fG : Finite G}
  (HG : forall x : G, ab_mul (nat_pow 2 e) x = mon_unit)
  : GrpLen (cyclic 2) e G.
Proof.
  induction e as [|e IHe] in G, fG, HG |- *.
  - exact (Build_Contr _ mon_unit (fun x => (HG x)^ @ grp_unit_r x)).
  - (* [V] is [G/2G], a finite power of [Z/2]. *)
    pose (V := ab_cokernel (ab_mul (A:=G) 2)).
    pose (q := grp_quotient_map : G $-> V).
    assert (HV : forall x : V, ab_mul 2 x = mon_unit).
    { rapply Quotient_ind_hprop; intro x.
      refine ((ab_mul_natural q 2 x)^ @ _).
      exact (grp_quotient_map_trivial (ab_image (ab_mul (A:=G) 2)) _
               (tr (x; idpath))). }
    assert (fV : Finite V).
    { napply finite_quotient.
      1-5: exact _.
      intros x y; exact (decidable_merely_finite _). }
    pose proof (m := finite_elementary HV); strip_truncations; apply tr.
    destruct m as [d phi].
    pose (p := grp_homo_compose phi q : G $-> ab_power (cyclic 2) d).
    assert (sp : IsSurjection p) by rapply conn_map_compose.
    exists (ab_kernel p), d, (abses_from_surjection p).
    refine (grp_iso_id, IHe (ab_kernel p) _ _).
    + (* The kernel is a decidable subset of [G]. *)
      assert (dp : DecidablePaths (ab_power (cyclic 2) d))
        by exact (decidablepaths_equiv _ phi _).
      exact (finite_detachable_subset (fun x => p x = mon_unit)).
    + (* An element [x] of the kernel is [2 y], so [2^e x = 2^(e+1) y = 0]. *)
      intros [x r]; apply path_sigma_hprop.
      refine (grp_pow_natural (subgroup_incl (grp_kernel p)) (nat_pow 2 e) (x; r) @ _).
      assert (r' : q x = mon_unit)
        by exact (equiv_inj phi (r @ (grp_homo_unit phi)^)).
      pose proof (m := related_quotient_paths
                         (in_cosetL (ab_image (ab_mul (A:=G) 2))) mon_unit x r'^).
      strip_truncations; destruct m as [y s].
      pose (s' := s @ ap (fun t => sg_op t x) grp_inv_unit @ grp_unit_l x).
      refine (ap (fun t => grp_pow t (nat_pow 2 e)) s'^ @ _).
      refine ((grp_pow_int_mul 2 (nat_pow 2 e) y)^ @ _).
      exact (ap (grp_pow y) (int_of_nat_mul 2 (nat_pow 2 e))^ @ HG y).
Defined.

(** ** Truncated types (Lemma 9.3) *)

(** The fiber of [T -> pTr n.+1 T] has the same homotopy group in degree [n.+2]
    as [T]. *)
Definition grp_iso_pi_pfiber_ptr `{Univalence} (n : nat) (T : pType)
  : GroupIsomorphism (abgroup_pi n T)
      (abgroup_pi n (pfiber (ptr : T ->* pTr n.+1 T))).
Proof.
  symmetry.
  pose (q := (ptr : T ->* pTr n.+1 T)).
  snapply Build_GroupIsomorphism.
  - exact (fmap (Pi n.+2) (pfib q)).
  - apply isequiv_surj_emb.
    + exact (issurj_fmap_pi_isexact (pfib q) q n.+2
               (c := contr_pi_istrunc n.+1 (pTr n.+1 T))).
    + exact (isembedding_fmap_pi_isexact (pfib q) q n.+1
               (c := contr_pi_istrunc n.+1 (pTr n.+1 T))).
Defined.

Section Truncated.
  Context `{Univalence} (k : AbGroup) (n : nat).

  (** [e 0 + ... + e (j-1)] *)
  Fixpoint sum (e : nat -> nat) (j : nat) : nat
    := match j with
       | O => 0
       | S j' => sum e j' + e j'
       end.

  (** Let [T] be [(m+1)]-connected and [(j+m+1)]-truncated, and suppose that its
      homotopy group in degree [i+m+2] has a filtration of length [e i].  Then [T]
      has length at most the sum of the [e i]. *)
  Theorem len_truncated (m : nat) (e : nat -> nat) (j : nat) (T : pType)
    `{cT : IsConnected m.+1 T} `{tT : IsTrunc (j + m).+1 T}
    (Hn : (j + m).+1 <= n)
    (HT : forall i, i < j -> GrpLen k (e i) (abgroup_pi (i + m) T))
    : Len k n (sum e j) T.
  Proof.
    induction j as [|j IHj] in T, cT, tT, Hn, HT |- *.
    - exact (len_contr k n T (Contr0 := contr_trunc_conn (Tr m.+1))).
    - pose (Y := pTr (j + m).+1 T).
      pose (q := (ptr : T ->* Y)).
      pose (F := pfiber q).
      assert (cq : IsConnMap (Tr (j + m).+1) q) by exact (conn_map_to_O T).
      assert (cF : IsConnected (j + m).+1 F) by exact (cq (point Y)).
      assert (tF : IsTrunc (j + m).+2 F) by exact _.
      refine (len_fiberseq k n (a := e j) (b := sum e j) (pfib q) q _ _).
      + (* The fiber is an Eilenberg-Mac Lane space. *)
        apply (len_equiv k n (pequiv_em_connected_truncated F (j + m).+1)).
        refine (len_em_grplen k n (e j) (abgroup_pi (j + m) F) (j + m).+1 Hn _).
        exact (grplen_iso k (grp_iso_pi_pfiber_ptr (j + m) T) (HT j _)).
      + (* The base is covered by the induction hypothesis. *)
        refine (IHj Y _ _ (leq_succ_l Hn) _).
        intros i l.
        refine (grplen_iso k _ (HT i (leq_succ_r l))).
        assert (c : IsConnMap (Tr (i + m).+2) q).
        { rapply (conn_map_O_leq _ (Tr (j + m).+1)).
          apply O_leq_Tr_leq.
          exact (trunc_index_leq_nat (leq_succ (nat_add_r_monotone m l))). }
        exact (grp_iso_pi_connmap (i + m).+1 q).
  Defined.

  (** The same for the truncation of a type [B] that need not be truncated itself. *)
  Corollary len_ptr (m : nat) (e : nat -> nat) (j : nat) (B : pType)
    `{cB : IsConnected m.+1 B} (Hn : (j + m).+1 <= n)
    (HB : forall i, i < j -> GrpLen k (e i) (abgroup_pi (i + m) B))
    : Len k n (sum e j) (pTr (j + m).+1 B).
  Proof.
    pose (q := (ptr : B ->* pTr (j + m).+1 B)).
    refine (len_truncated m e j (pTr (j + m).+1 B) Hn (fun i l => _)).
    refine (grplen_iso k _ (HB i l)).
    assert (c : IsConnMap (Tr (i + m).+2) q).
    { rapply (conn_map_O_leq _ (Tr (j + m).+1)).
      apply O_leq_Tr_leq.
      exact (trunc_index_leq_nat (leq_succ (nat_add_r_monotone m l))). }
    exact (grp_iso_pi_connmap (i + m).+1 q).
  Defined.

End Truncated.

(** Lemma 9.3 with the hypotheses of the paper, for [k := cyclic 2]: let [B] be
    [(m+1)]-connected, and suppose that for [i < j] its homotopy group in degree
    [i+m+2] is finite and killed by [2^(e i)].  Then the [(j+m+1)]-truncation of [B]
    has length at most the sum of the [e i].  (The paper writes [N'] for our [m+2]
    and [j] for our [j+m+1].) *)
Theorem len_ptr_finite `{Univalence} (n m : nat) (e : nat -> nat) (j : nat)
  (B : pType) `{cB : IsConnected m.+1 B} (Hn : (j + m).+1 <= n)
  (fB : forall i, i < j -> Finite (abgroup_pi (i + m) B))
  (HB : forall i, i < j ->
    forall x : abgroup_pi (i + m) B, ab_mul (nat_pow 2 (e i)) x = mon_unit)
  : Len (cyclic 2) n (sum e j) (pTr (j + m).+1 B).
Proof.
  refine (len_ptr (cyclic 2) n m e j B Hn (fun i l => _)).
  exact (grplen_finite (e i) _ (fG := fB i l) (HB i l)).
Defined.

(** ** The statements in the form used for the convergence theorem *)

Section Tower.
  Context `{Univalence} (k : AbGroup) (n : nat).

  (** The composite [A r -> ... -> A 1 -> A 0] in a tower. *)
  Fixpoint tower_map (r : nat) (A : nat -> pType) (w : forall i, A i.+1 ->* A i)
    : A r ->* A 0
    := match r with
       | O => pmap_idmap
       | S r' => w 0 o* tower_map r' (fun i => A i.+1) (fun i => w i.+1)
       end.

  Definition filt_tower_map (r : nat) (A : nat -> pType)
    (w : forall i, A i.+1 ->* A i) (Nw : forall i, IsNull k n (w i))
    : Filt k n r (tower_map r A w).
  Proof.
    induction r as [|r IHr] in A, w, Nw |- *.
    - exact tt.
    - refine (A 1; w 0; tower_map r (fun i => A i.+1) (fun i => w i.+1); _).
      exact (Nw 0, IHr _ _ (fun i => Nw i.+1), reflexivity _).
  Defined.

  (** If [pTr N B] has length at most [r], then a map to [B] induces zero on [Pi i]
      for [1 <= i <= N] after precomposition with a map of filtration at least [r]. *)
  Corollary pi_filt_trivial {r N : nat} {A A0 B : pType}
    (l : Len k n r (pTr N B)) (h : A ->* A0) (Hh : Filt k n r h) (c : A0 ->* B)
    (i : nat) (Hi : i.+1 <= N) (x : Pi i.+1 A)
    : fmap (Pi i.+1) (c o* h) x = mon_unit.
  Proof.
    revert x; pose proof (m := l A A0 h Hh (ptr o* c)); strip_truncations.
    intro x.
    assert (cq : IsConnMap (Tr i.+1) (ptr : B ->* pTr N B)).
    { rapply (conn_map_O_leq _ (Tr N)).
      apply O_leq_Tr_leq; exact (trunc_index_leq_nat Hi). }
    assert (z : fmap (Pi i.+1) (@pconst A (pTr N B)) x = mon_unit).
    { (* The constant map factors through [pUnit]. *)
      refine (fmap2 (Pi i.+1) (f := pconst)
                (g := @pconst pUnit (pTr N B) o* @pconst A pUnit)
                (precompose_pconst _)^* x @ _).
      refine (fmap_comp (Pi i.+1) (@pconst A pUnit) (@pconst pUnit (pTr N B)) x @ _).
      pose (contr_pi_contr i.+1 pUnit).
      refine (ap (fmap (Pi i.+1) (@pconst pUnit (pTr N B)))
                (path_contr (fmap (Pi i.+1) (@pconst A pUnit) x) mon_unit) @ _).
      exact (grp_homo_unit (fmap (Pi i.+1) (@pconst pUnit (pTr N B)))). }
    apply (equiv_inj (grp_iso_pi_connmap i (ptr : B ->* pTr N B))).
    refine (_ @ (grp_homo_unit _)^).
    refine ((fmap_comp (Pi i.+1) (c o* h) (ptr : B ->* pTr N B) x)^ @ _).
    refine (fmap2 (Pi i.+1) ((pmap_compose_assoc _ _ _)^* @* m) x @ _).
    exact z.
  Defined.

End Tower.
