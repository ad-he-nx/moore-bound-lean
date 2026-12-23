module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk40 : stripCertificateChunkCheck30 2 stripCertificate2 10240 = true := by
  decide +kernel

theorem stripCertificate2_chunk41 : stripCertificateChunkCheck30 2 stripCertificate2 10496 = true := by
  decide +kernel

theorem stripCertificate2_chunk42 : stripCertificateChunkCheck30 2 stripCertificate2 10752 = true := by
  decide +kernel

theorem stripCertificate2_chunk43 : stripCertificateChunkCheck30 2 stripCertificate2 11008 = true := by
  decide +kernel

theorem stripCertificate2_chunk44 : stripCertificateChunkCheck30 2 stripCertificate2 11264 = true := by
  decide +kernel

theorem stripCertificate2_chunk45 : stripCertificateChunkCheck30 2 stripCertificate2 11520 = true := by
  decide +kernel

theorem stripCertificate2_chunk46 : stripCertificateChunkCheck30 2 stripCertificate2 11776 = true := by
  decide +kernel

theorem stripCertificate2_chunk47 : stripCertificateChunkCheck30 2 stripCertificate2 12032 = true := by
  decide +kernel

end HalvingLines
