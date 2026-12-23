module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk40 : stripCertificateChunkCheck30 3 stripCertificate3 10240 = true := by
  decide +kernel

theorem stripCertificate3_chunk41 : stripCertificateChunkCheck30 3 stripCertificate3 10496 = true := by
  decide +kernel

theorem stripCertificate3_chunk42 : stripCertificateChunkCheck30 3 stripCertificate3 10752 = true := by
  decide +kernel

theorem stripCertificate3_chunk43 : stripCertificateChunkCheck30 3 stripCertificate3 11008 = true := by
  decide +kernel

theorem stripCertificate3_chunk44 : stripCertificateChunkCheck30 3 stripCertificate3 11264 = true := by
  decide +kernel

theorem stripCertificate3_chunk45 : stripCertificateChunkCheck30 3 stripCertificate3 11520 = true := by
  decide +kernel

theorem stripCertificate3_chunk46 : stripCertificateChunkCheck30 3 stripCertificate3 11776 = true := by
  decide +kernel

theorem stripCertificate3_chunk47 : stripCertificateChunkCheck30 3 stripCertificate3 12032 = true := by
  decide +kernel

end HalvingLines
