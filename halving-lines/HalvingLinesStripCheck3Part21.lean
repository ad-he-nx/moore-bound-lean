module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk168 : stripCertificateChunkCheck30 3 stripCertificate3 43008 = true := by
  decide +kernel

theorem stripCertificate3_chunk169 : stripCertificateChunkCheck30 3 stripCertificate3 43264 = true := by
  decide +kernel

theorem stripCertificate3_chunk170 : stripCertificateChunkCheck30 3 stripCertificate3 43520 = true := by
  decide +kernel

theorem stripCertificate3_chunk171 : stripCertificateChunkCheck30 3 stripCertificate3 43776 = true := by
  decide +kernel

theorem stripCertificate3_chunk172 : stripCertificateChunkCheck30 3 stripCertificate3 44032 = true := by
  decide +kernel

theorem stripCertificate3_chunk173 : stripCertificateChunkCheck30 3 stripCertificate3 44288 = true := by
  decide +kernel

theorem stripCertificate3_chunk174 : stripCertificateChunkCheck30 3 stripCertificate3 44544 = true := by
  decide +kernel

theorem stripCertificate3_chunk175 : stripCertificateChunkCheck30 3 stripCertificate3 44800 = true := by
  decide +kernel

end HalvingLines
